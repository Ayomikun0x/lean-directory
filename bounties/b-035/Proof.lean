import LeanGuard

open LeanGuard

private theorem aux_bind_some {α β : Type} {x : Option α} {f : α → Option β} {b : β}
    (h : x >>= f = some b) : ∃ a, x = some a ∧ f a = some b := by
  cases x with
  | none => simp at h
  | some a => exact ⟨a, rfl, h⟩

private theorem aux_decLE_lt (k : Bytes) : decLE k < 256 ^ k.length := by
  induction k with
  | nil => simp [decLE]
  | cons b bs ih =>
    have hb : b.toNat < 256 := b.toNat_lt
    simp only [List.length_cons, decLE, Nat.pow_succ]
    omega

private theorem aux_encLE_decLE (k : Bytes) : encLE k.length (decLE k) = k := by
  induction k with
  | nil => rfl
  | cons b bs ih =>
    have hb : b.toNat < 256 := b.toNat_lt
    have hmod : (b.toNat + 256 * decLE bs) % 256 = b.toNat := by omega
    have hdiv : (b.toNat + 256 * decLE bs) / 256 = decLE bs := by omega
    simp only [List.length_cons, decLE, encLE, hmod, hdiv, ih]
    simp

private theorem aux_takeN_spec {w : Nat} {bs k r : Bytes}
    (h : takeN w bs = some (k, r)) : k.length = w ∧ bs = k ++ r := by
  unfold takeN at h
  split at h
  case isTrue hw =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp [List.length_take, hw], (List.take_append_drop w bs).symm⟩
  case isFalse =>
    simp at h

private theorem aux_readLE_spec {w : Nat} {bs r : Bytes} {n : Nat}
    (h : readLE w bs = some (n, r)) : n < 256 ^ w ∧ bs = encLE w n ++ r := by
  unfold readLE at h
  cases ht : takeN w bs with
  | none => simp [ht] at h
  | some p =>
    obtain ⟨k, r'⟩ := p
    rw [ht] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hklen, hbs⟩ := aux_takeN_spec ht
    subst hbs
    constructor
    · have hlt := aux_decLE_lt k
      rw [hklen] at hlt
      exact hlt
    · have henc : encLE w (decLE k) = k := by
        rw [← hklen]
        exact aux_encLE_decLE k
      rw [henc]

private theorem aux_done_spec {α : Type} {a b : α} {r : Bytes}
    (h : done a r = some b) : r = [] ∧ a = b := by
  unfold done at h
  split at h
  case isTrue hr =>
    simp only [Option.some.injEq] at h
    exact ⟨hr, h⟩
  case isFalse =>
    simp at h

private theorem aux_decodeOptKey_spec {bs r : Bytes} {k : Option Pubkey}
    (h : decodeOptKey bs = some (k, r)) :
    (k = none ∧ bs = 0 :: r) ∨
    (∃ key, k = some key ∧ key.length = 32 ∧ bs = 1 :: (key ++ r)) := by
  unfold decodeOptKey at h
  split at h
  case h_1 r' =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Or.inl ⟨rfl, rfl⟩
  case h_2 r' =>
    cases ht : takeN 32 r' with
    | none => simp [ht] at h
    | some p =>
      obtain ⟨key, r''⟩ := p
      rw [ht] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hklen, hr'⟩ := aux_takeN_spec ht
      exact Or.inr ⟨key, rfl, hklen, by rw [hr']⟩
  case h_3 =>
    simp at h

open LeanGuard in
theorem LeanGuard.decodeOp_canonical (k : Kind) (d : Bytes) (op : Op)
    (h : decodeOp k d = some op) :
    op.kind = k ∧ op.WellFormed ∧ encodeOp op = d := by
  cases k with
  | system =>
    change decodeSystem d = some op at h
    unfold decodeSystem at h
    split at h
    case h_1 r =>
      obtain ⟨⟨n, r1⟩, h1, h'⟩ := aux_bind_some h
      clear h
      dsimp only at h'
      obtain ⟨rfl, rfl⟩ := aux_done_spec h'
      obtain ⟨hn, hr⟩ := aux_readLE_spec h1
      subst hr
      refine ⟨rfl, ?_, by simp [encodeOp]⟩
      show n < 2 ^ 64
      exact hn
    case h_2 =>
      simp at h
  | token =>
    change decodeToken d = some op at h
    unfold decodeToken at h
    split at h
    case h_1 r =>
      obtain ⟨⟨a, r1⟩, h1, h'⟩ := aux_bind_some h
      clear h
      dsimp only at h'
      obtain ⟨rfl, rfl⟩ := aux_done_spec h'
      obtain ⟨ha, hr⟩ := aux_readLE_spec h1
      subst hr
      refine ⟨rfl, ?_, by simp [encodeOp]⟩
      show a < 2 ^ 64
      exact ha
    case h_2 r =>
      obtain ⟨⟨a, r1⟩, h1, h'⟩ := aux_bind_some h
      clear h
      dsimp only at h'
      obtain ⟨⟨dec, r2⟩, h2, h''⟩ := aux_bind_some h'
      clear h'
      dsimp only at h''
      obtain ⟨rfl, rfl⟩ := aux_done_spec h''
      obtain ⟨ha, hr⟩ := aux_readLE_spec h1
      obtain ⟨hdec, hr1⟩ := aux_readLE_spec h2
      subst hr
      subst hr1
      refine ⟨rfl, ⟨?_, ?_⟩, by simp [encodeOp]⟩
      · exact ha
      · simpa using hdec
    case h_3 r =>
      obtain ⟨⟨a, r1⟩, h1, h'⟩ := aux_bind_some h
      clear h
      dsimp only at h'
      obtain ⟨rfl, rfl⟩ := aux_done_spec h'
      obtain ⟨ha, hr⟩ := aux_readLE_spec h1
      subst hr
      refine ⟨rfl, ?_, by simp [encodeOp]⟩
      show a < 2 ^ 64
      exact ha
    case h_4 r =>
      obtain ⟨⟨a, r1⟩, h1, h'⟩ := aux_bind_some h
      clear h
      dsimp only at h'
      obtain ⟨⟨dec, r2⟩, h2, h''⟩ := aux_bind_some h'
      clear h'
      dsimp only at h''
      obtain ⟨rfl, rfl⟩ := aux_done_spec h''
      obtain ⟨ha, hr⟩ := aux_readLE_spec h1
      obtain ⟨hdec, hr1⟩ := aux_readLE_spec h2
      subst hr
      subst hr1
      refine ⟨rfl, ⟨?_, ?_⟩, by simp [encodeOp]⟩
      · exact ha
      · simpa using hdec
    case h_5 r =>
      obtain ⟨⟨t, r1⟩, h1, h'⟩ := aux_bind_some h
      clear h
      dsimp only at h'
      obtain ⟨⟨keyOpt, r2⟩, h2, h''⟩ := aux_bind_some h'
      clear h'
      dsimp only at h''
      obtain ⟨rfl, rfl⟩ := aux_done_spec h''
      obtain ⟨ht, hr⟩ := aux_readLE_spec h1
      subst hr
      have ht' : t < 2 ^ 8 := by simpa using ht
      rcases aux_decodeOptKey_spec h2 with ⟨rfl, hr1⟩ | ⟨key, rfl, hklen, hr1⟩
      · subst hr1
        refine ⟨rfl, ⟨ht', ?_⟩, by simp [encodeOp]⟩
        intro key hk
        simp at hk
      · subst hr1
        refine ⟨rfl, ⟨ht', ?_⟩, by simp [encodeOp]⟩
        intro key' hk
        simp only [Option.some.injEq] at hk
        subst hk
        exact hklen
    case h_6 r =>
      obtain ⟨rfl, rfl⟩ := aux_done_spec h
      exact ⟨rfl, trivial, rfl⟩
    case h_7 r =>
      obtain ⟨⟨a, r1⟩, h1, h'⟩ := aux_bind_some h
      clear h
      dsimp only at h'
      obtain ⟨rfl, rfl⟩ := aux_done_spec h'
      obtain ⟨ha, hr⟩ := aux_readLE_spec h1
      subst hr
      refine ⟨rfl, ?_, by simp [encodeOp]⟩
      show a < 2 ^ 64
      exact ha
    case h_8 r =>
      obtain ⟨⟨a, r1⟩, h1, h'⟩ := aux_bind_some h
      clear h
      dsimp only at h'
      obtain ⟨⟨dec, r2⟩, h2, h''⟩ := aux_bind_some h'
      clear h'
      dsimp only at h''
      obtain ⟨rfl, rfl⟩ := aux_done_spec h''
      obtain ⟨ha, hr⟩ := aux_readLE_spec h1
      obtain ⟨hdec, hr1⟩ := aux_readLE_spec h2
      subst hr
      subst hr1
      refine ⟨rfl, ⟨?_, ?_⟩, by simp [encodeOp]⟩
      · exact ha
      · simpa using hdec
    case h_9 =>
      simp at h
  | computeBudget =>
    change decodeComputeBudget d = some op at h
    unfold decodeComputeBudget at h
    split at h
    case h_1 r =>
      obtain ⟨⟨u, r1⟩, h1, h'⟩ := aux_bind_some h
      clear h
      dsimp only at h'
      obtain ⟨rfl, rfl⟩ := aux_done_spec h'
      obtain ⟨hu, hr⟩ := aux_readLE_spec h1
      subst hr
      refine ⟨rfl, ?_, by simp [encodeOp]⟩
      show u < 2 ^ 32
      exact hu
    case h_2 r =>
      obtain ⟨⟨p, r1⟩, h1, h'⟩ := aux_bind_some h
      clear h
      dsimp only at h'
      obtain ⟨rfl, rfl⟩ := aux_done_spec h'
      obtain ⟨hp, hr⟩ := aux_readLE_spec h1
      subst hr
      refine ⟨rfl, ?_, by simp [encodeOp]⟩
      show p < 2 ^ 64
      exact hp
    case h_3 =>
      simp at h
  | escrow =>
    change (decodeEsc d).map Op.esc = some op at h
    cases he : decodeEsc d with
    | none => simp [he] at h
    | some e =>
      rw [he] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      unfold decodeEsc at he
      split at he
      case h_1 r =>
        obtain ⟨⟨a, r1⟩, h1, h'⟩ := aux_bind_some he
        clear he
        dsimp only at h'
        obtain ⟨rfl, rfl⟩ := aux_done_spec h'
        obtain ⟨halen, hr⟩ := aux_takeN_spec h1
        subst hr
        exact ⟨rfl, halen, by simp [encodeOp]⟩
      case h_2 r =>
        obtain ⟨⟨hh, r1⟩, h1, h'⟩ := aux_bind_some he
        clear he
        dsimp only at h'
        obtain ⟨rfl, rfl⟩ := aux_done_spec h'
        obtain ⟨hhlen, hr⟩ := aux_takeN_spec h1
        subst hr
        exact ⟨rfl, hhlen, by simp [encodeOp]⟩
      case h_3 r =>
        obtain ⟨⟨ph, r1⟩, h1, h'⟩ := aux_bind_some he
        clear he
        dsimp only at h'
        obtain ⟨⟨pay, r2⟩, h2, h''⟩ := aux_bind_some h'
        clear h'
        dsimp only at h''
        obtain ⟨⟨salt, r3⟩, h3, h'''⟩ := aux_bind_some h''
        clear h''
        dsimp only at h'''
        obtain ⟨⟨n, r4⟩, h4, h''''⟩ := aux_bind_some h'''
        clear h'''
        dsimp only at h''''
        obtain ⟨⟨proof, r5⟩, h5, h'''''⟩ := aux_bind_some h''''
        clear h''''
        dsimp only at h'''''
        obtain ⟨⟨pv, r6⟩, h6, h''''''⟩ := aux_bind_some h'''''
        clear h'''''
        dsimp only at h''''''
        obtain ⟨rfl, rfl⟩ := aux_done_spec h''''''
        obtain ⟨hphlen, hr⟩ := aux_takeN_spec h1
        obtain ⟨hpaylen, hr1⟩ := aux_takeN_spec h2
        obtain ⟨hsaltlen, hr2⟩ := aux_takeN_spec h3
        obtain ⟨hn, hr3⟩ := aux_readLE_spec h4
        obtain ⟨hprooflen, hr4⟩ := aux_takeN_spec h5
        obtain ⟨hpvlen, hr5⟩ := aux_takeN_spec h6
        subst hr
        subst hr1
        subst hr2
        subst hr3
        subst hr4
        subst hr5
        have hproofbound : proof.length < 2 ^ 32 := by
          rw [hprooflen]
          exact hn
        refine ⟨rfl, ⟨hphlen, hpaylen, hsaltlen, hproofbound, hpvlen⟩, ?_⟩
        simp only [encodeOp, ← hprooflen, List.append_nil]
      case h_4 =>
        simp only [Option.some.injEq] at he
        subst he
        exact ⟨rfl, trivial, rfl⟩
      case h_5 =>
        simp only [Option.some.injEq] at he
        subst he
        exact ⟨rfl, trivial, rfl⟩
      case h_6 r =>
        obtain ⟨⟨key, r1⟩, h1, h'⟩ := aux_bind_some he
        clear he
        dsimp only at h'
        obtain ⟨rfl, rfl⟩ := aux_done_spec h'
        obtain ⟨hklen, hr⟩ := aux_takeN_spec h1
        subst hr
        exact ⟨rfl, hklen, by simp [encodeOp]⟩
      case h_7 =>
        simp at he
  | ata =>
    change decodeAta d = some op at h
    unfold decodeAta at h
    split at h
    case h_1 =>
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨rfl, trivial, rfl⟩
    case h_2 =>
      simp at h
  | memo =>
    change some (Op.memo d) = some op at h
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨rfl, trivial, rfl⟩
