/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.PegReversals

/-!
# Peg inflations for reversal balls

The interval and prefix constructions split a signed block wherever a reversal cuts its
inflation. `split_grid` refines the block assignment at a chosen cut, allowing either new
block to be empty. The clean inflations are patterns, so the same comparison lemmas identify
the maximal generators in both constructions.

## References

* [G. Cerbai and L. Ferrari, *Permutation patterns in genome rearrangement problems: the
  reversal model* (arXiv v1, Theorem 2.7)][cerbaiFerrari2019reversal].
-/

namespace ReversalPattern

/-- **Peg monotone inflation along `b`.** The entries of `q` are assigned weakly increasingly to
the entries of `α`; distinct blocks have the value order of `α`, two entries of one block ascend
at a plus and descend at a minus, and a signed entry of `q` carries the sign of its block. -/
@[expose] public def PegGrid (α q : Peg) (b : Fin q.size → Fin α.size) : Prop :=
  (∀ i j, i < j → b i ≤ b j) ∧
  (∀ i j, b i ≠ b j → (q.perm i < q.perm j ↔ α.perm (b i) < α.perm (b j))) ∧
  (∀ i j, i < j → b i = b j →
      (α.mark (b i) = 1 ∧ q.perm i < q.perm j) ∨ (α.mark (b i) = -1 ∧ q.perm j < q.perm i)) ∧
  ∀ i, q.mark i = 0 ∨ q.mark i = α.mark (b i)

namespace PegInflation

public section

-- Relabelling the entries does not change whether a sorting sequence exists.
theorem sorts_relabel {n : ℕ} (kind : MoveKind) (e : Equiv.Perm (Fin n))
    (t : Fin n → Fin n → Bool) (k : ℕ) (r : Fin n → Fin n → Bool) (s : Fin n → SignType)
    (h : sorts kind t k r s = true) :
    sorts kind (fun i j => t (e i) (e j)) k (fun i j => r (e i) (e j)) (fun i => s (e i)) =
      true := by
  induction k generalizing r s with
  | zero =>
    simp only [sorts, decide_eq_true_eq] at h ⊢
    exact ⟨fun i j => h.1 _ _, fun i => h.2 _⟩
  | succ k ih =>
    simp only [sorts, decide_eq_true_eq] at h ⊢
    obtain ⟨z, hz, hinit, hs⟩ := h
    exact ⟨fun i => z (e i), fun i j hij => hz _ _ hij, fun h i => hinit h _, ih _ _ hs⟩

theorem sorts_relabel_iff {n : ℕ} (kind : MoveKind) (e : Equiv.Perm (Fin n))
    (t : Fin n → Fin n → Bool) (k : ℕ) (r : Fin n → Fin n → Bool) (s : Fin n → SignType) :
    sorts kind (fun i j => t (e i) (e j)) k (fun i j => r (e i) (e j)) (fun i => s (e i)) =
      true ↔ sorts kind t k r s = true := by
  refine ⟨fun h => ?_, sorts_relabel kind e t k r s⟩
  have := sorts_relabel kind e.symm _ k _ _ h
  simpa only [Equiv.apply_symm_apply] using this

-- A set of positions closed under going left is an initial segment.
theorem exists_cut {n : ℕ} (P : Fin n → Prop) (hP : ∀ i j : Fin n, i < j → P j → P i) :
    ∃ r ≤ n, ∀ i : Fin n, P i ↔ i.val < r := by
  classical
  have hex : ∃ m, ∀ i : Fin n, m ≤ i.val → ¬ P i := ⟨n, fun i hi => absurd i.isLt (by omega)⟩
  refine ⟨Nat.find hex, Nat.find_min' hex fun i hi => absurd i.isLt (by omega), fun i => ?_⟩
  constructor
  · intro hi
    by_contra h
    exact Nat.find_spec hex i (by omega) hi
  · intro hi
    have hmin := Nat.find_min hex hi
    push Not at hmin
    obtain ⟨j, hj, hPj⟩ := hmin
    rcases Nat.lt_or_ge i.val j.val with h | h
    · exact hP i j h hPj
    · have : i = j := Fin.ext (by omega)
      exact this ▸ hPj

theorem inBall_zero_iff (q : Peg) {kind : MoveKind} :
    q.InBall kind 0 ↔ (∀ i, q.perm i = i) ∧ ∀ i, q.mark i ≠ -1 := by
  unfold Peg.InBall
  simp only [sorts, decide_eq_true_eq, decide_eq_decide]
  refine and_congr_left fun _ => ⟨fun h i => ?_, fun h i j => by rw [h i, h j]⟩
  have hmono : StrictMono q.perm := fun a b hab => (h a b).mp hab
  exact congrFun hmono.eq_id i

/-- The one-based one-line notation of a permutation. -/
@[expose] def oneLine {n : ℕ} (σ : Equiv.Perm (Fin n)) : List ℕ := List.ofFn fun i => (σ i).val + 1

theorem oneLine_eq_range'_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    oneLine σ = List.range' 1 n ↔ ∀ i, σ i = i := by
  constructor
  · intro h i
    have := congrArg (fun l => l[i.val]?) h
    simp only [oneLine, List.getElem?_ofFn, List.getElem?_range', i.isLt] at this
    apply Fin.ext
    simp at this
    omega
  · intro h
    apply List.ext_getElem
    · simp [oneLine]
    · intro i h1 h2
      simp [oneLine, h, List.getElem_range']
      omega

/-- The peg `1⁺`. -/
@[expose] def unitPeg : Peg := ⟨1, 1, fun _ => 1⟩

theorem unitPeg_clean : unitPeg.Clean := by
  intro i j hij
  exact absurd (hij ▸ j.isLt) (by change ¬ i.val + 1 < 1; omega)

theorem unitPeg_ball (kind : MoveKind) : unitPeg.InBall kind 0 := by
  rw [inBall_zero_iff]
  exact ⟨fun _ => rfl, fun _ => (by decide : (1 : SignType) ≠ -1)⟩

/-- The single-entry unit peg has a nonzero sign mark. -/
theorem unitPeg_signed (i : Fin unitPeg.size) : unitPeg.mark i ≠ 0 :=
  (by decide : (1 : SignType) ≠ 0)

theorem grid_unit_of_ball {q : Peg} {kind : MoveKind} (hq : q.InBall kind 0) :
    ∃ b, PegGrid unitPeg q b := by
  rw [inBall_zero_iff] at hq
  refine ⟨fun _ => (⟨0, Nat.one_pos⟩ : Fin 1), fun _ _ _ => le_refl _,
    fun _ _ h => absurd rfl h, fun i j hij _ => Or.inl ⟨rfl, ?_⟩, fun i => ?_⟩
  · rw [hq.1, hq.1]; exact hij
  · have h := hq.2 i
    change q.mark i = 0 ∨ q.mark i = 1
    revert h
    generalize q.mark i = x
    revert x
    decide

theorem ball_zero_of_grid {p q : Peg} {b : Fin q.size → Fin p.size} {kind : MoveKind}
    (h : PegGrid p q b) (hp : p.InBall kind 0) : q.InBall kind 0 := by
  rw [inBall_zero_iff] at hp ⊢
  obtain ⟨hmono, hord, hblock, hmark⟩ := h
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have hsm : StrictMono q.perm := by
      intro i j hij
      by_cases hb : b i = b j
      · rcases hblock i j hij hb with ⟨-, h⟩ | ⟨h, -⟩
        · exact h
        · exact absurd h (hp.2 _)
      · have hlt : b i < b j := lt_of_le_of_ne (hmono i j hij) hb
        refine (hord i j hb).mpr ?_
        rw [hp.1, hp.1]
        exact hlt
    exact congrFun hsm.eq_id i
  · rcases hmark i with h | h
    · rw [h]; decide
    · rw [h]; exact hp.2 _

/-! ### Inflating one entry -/

/-- The value at position `p` of the inflation of entry `j` (value `a`) of `α` into the two
values `a, a + 1`, ascending at a plus or dot and descending at a minus; the other values above
`a` move up by one. -/
@[expose] def splitVal (α : Peg) (j : Fin α.size) (p : Fin (α.size + 1)) : ℕ :=
  if (α.perm (j.predAbove p)).val < (α.perm j).val then (α.perm (j.predAbove p)).val
  else if (α.perm j).val < (α.perm (j.predAbove p)).val then (α.perm (j.predAbove p)).val + 1
  else if (p.val = j.val + 1 ∧ α.mark j ≠ -1) ∨ (p.val ≠ j.val + 1 ∧ α.mark j = -1) then
    (α.perm j).val + 1
  else (α.perm j).val

theorem splitVal_lt (α : Peg) (j : Fin α.size) (p : Fin (α.size + 1)) :
    splitVal α j p < α.size + 1 := by
  have h1 := (α.perm (j.predAbove p)).isLt
  have h2 := (α.perm j).isLt
  unfold splitVal
  split_ifs <;> omega

theorem predAbove_eq_self_iff {n : ℕ} (j : Fin n) (p : Fin (n + 1)) :
    j.predAbove p = j ↔ p.val = j.val ∨ p.val = j.val + 1 := by
  constructor
  · intro h
    by_cases hp : p = j.castSucc
    · exact Or.inl (congrArg Fin.val hp)
    · have he := (Fin.succAbove_predAbove hp).symm
      rw [h, Fin.succAbove_castSucc_self] at he
      exact Or.inr (congrArg Fin.val he)
  · rintro (h | h)
    · rw [show p = j.castSucc from Fin.ext h, Fin.predAbove_castSucc_self]
    · rw [show p = j.succ from Fin.ext h, Fin.predAbove_succ_self]

private theorem copies_of_predAbove_eq {n : ℕ} {j : Fin n} {p q : Fin (n + 1)} (hlt : p < q)
    (heq : j.predAbove p = j.predAbove q) : p = j.castSucc ∧ q = j.succ := by
  have hv := congrArg Fin.val heq
  simp only [Fin.predAbove, apply_dite Fin.val, Fin.val_pred, Fin.coe_castPred, dite_eq_ite,
    Fin.lt_def, Fin.val_castSucc] at hv
  change p.val < q.val at hlt
  simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  split_ifs at hv <;> omega

/-- Adjacent positions project to adjacent entries unless they are the two copies of `t`. -/
theorem predAbove_adjacent {n : ℕ} (t : Fin n) {i j : Fin (n + 1)} (hij : i.val + 1 = j.val)
    (hne : i.val ≠ t.val) : (t.predAbove i).val + 1 = (t.predAbove j).val := by
  simp only [Fin.predAbove, apply_dite Fin.val, Fin.val_pred, Fin.coe_castPred, dite_eq_ite,
    Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> omega

theorem splitVal_first {α : Peg} (j : Fin α.size) :
    splitVal α j j.castSucc = (α.perm j).val + if α.mark j = -1 then 1 else 0 := by
  unfold splitVal
  rw [Fin.predAbove_castSucc_self]
  by_cases hμ : α.mark j = -1 <;> simp [hμ]

theorem splitVal_second {α : Peg} (j : Fin α.size) :
    splitVal α j j.succ = (α.perm j).val + if α.mark j = -1 then 0 else 1 := by
  unfold splitVal
  rw [Fin.predAbove_succ_self]
  by_cases hμ : α.mark j = -1 <;> simp [hμ]

theorem splitVal_injective (α : Peg) (j : Fin α.size) : Function.Injective (splitVal α j) := by
  intro p q h
  by_cases hs : j.predAbove p = j.predAbove q
  · have hdiff : splitVal α j j.castSucc ≠ splitVal α j j.succ := by
      rw [splitVal_first, splitVal_second]
      split_ifs <;> omega
    rcases lt_trichotomy p q with hlt | heq | hgt
    · obtain ⟨rfl, rfl⟩ := copies_of_predAbove_eq hlt hs
      exact (hdiff h).elim
    · exact heq
    · obtain ⟨rfl, rfl⟩ := copies_of_predAbove_eq hgt hs.symm
      exact (hdiff h.symm).elim
  · exfalso
    have hne : (α.perm (j.predAbove p)).val ≠ (α.perm (j.predAbove q)).val :=
      fun h' => hs (α.perm.injective (Fin.ext h'))
    unfold splitVal at h
    split_ifs at h <;> omega

/-- **Inflating one entry.** Entry `j` of `α` becomes two consecutive values with its sign. -/
@[expose] noncomputable def splitPeg (α : Peg) (j : Fin α.size) : Peg where
  size := α.size + 1
  perm := Equiv.ofBijective (fun p => ⟨splitVal α j p, splitVal_lt α j p⟩)
    (Finite.injective_iff_bijective.mp fun _ _ h => splitVal_injective α j (congrArg Fin.val h))
  mark := fun p => α.mark (j.predAbove p)

theorem splitPeg_perm_val (α : Peg) (j : Fin α.size) (p : Fin (α.size + 1)) :
    ((splitPeg α j).perm p).val = splitVal α j p := rfl

theorem splitPeg_mark (α : Peg) (j : Fin α.size) (p : Fin (α.size + 1)) :
    (splitPeg α j).mark p = α.mark (j.predAbove p) := rfl

theorem signType_cases (x : SignType) (hx : x ≠ 0) : x = 1 ∨ x = -1 := by
  revert x
  decide

/-- The inflation of a signed entry is a peg inflation along `Fin.predAbove`. -/
theorem pegGrid_splitPeg (α : Peg) (j : Fin α.size) (hμ : α.mark j ≠ 0) :
    PegGrid α (splitPeg α j) j.predAbove := by
  refine ⟨fun (p p' : Fin (α.size + 1)) hpp => ?_, fun (p p' : Fin (α.size + 1)) hne => ?_,
    fun (p p' : Fin (α.size + 1)) hpp heq => ?_, fun p => Or.inr rfl⟩
  · exact j.predAbove_right_monotone hpp.le
  · have hv : (α.perm (j.predAbove p)).val ≠ (α.perm (j.predAbove p')).val :=
      fun h => hne (α.perm.injective (Fin.ext h))
    change (splitPeg α j).perm p < (splitPeg α j).perm p' ↔ _
    rw [Fin.lt_def, Fin.lt_def, splitPeg_perm_val, splitPeg_perm_val]
    unfold splitVal
    split_ifs <;> omega
  · obtain ⟨rfl, rfl⟩ := copies_of_predAbove_eq hpp heq
    rcases signType_cases _ hμ with h | h <;>
      simp [Fin.lt_def, splitPeg_perm_val, splitVal_first, splitVal_second, h]

theorem splitVal_of_ne {α : Peg} {j : Fin α.size} {p : Fin (α.size + 1)}
    (hp : j.predAbove p ≠ j) :
    splitVal α j p = if (α.perm (j.predAbove p)).val < (α.perm j).val then
      (α.perm (j.predAbove p)).val else (α.perm (j.predAbove p)).val + 1 := by
  have hne : (α.perm (j.predAbove p)).val ≠ (α.perm j).val :=
    fun h => hp (α.perm.injective (Fin.ext h))
  unfold splitVal
  split_ifs <;> omega

-- In a single block, its sign determines every comparison, in either direction.
private theorem grid_cmp {p q : Peg} {b : Fin q.size → Fin p.size} (h : PegGrid p q b)
    {i j : Fin q.size} (hb : b i = b j) : q.perm i < q.perm j ↔
      if p.mark (b i) = -1 then j < i else i < j := by
  have hsign : (1 : SignType) ≠ -1 := by decide
  rcases lt_trichotomy i j with hij | rfl | hji
  · have := h.2.2.1 i j hij hb
    grind
  · simp
  · have := h.2.2.1 j i hji hb.symm
    grind

/-- The block index of `b` containing cut position `s` (taking block `0` when `s = 0`). -/
@[expose] def cutBlock {n m : ℕ} (b : Fin n → Fin m) (hm : 0 < m) (s : ℕ) (hs : s ≤ n) : Fin m :=
  if h : s = 0 then ⟨0, hm⟩ else b ⟨s - 1, by omega⟩

/-- Splitting the block `cutBlock b hpos s hs` refines a peg grid at cut position `s`, placing
indices `< s` into blocks `< j + 1` and indices `≥ s` into blocks `≥ j + 1`. -/
theorem split_grid {p q : Peg} {b : Fin q.size → Fin p.size} (h : PegGrid p q b)
    (hp : ∀ i, p.mark i ≠ 0) (hpos : 0 < p.size) (s : ℕ) (hs : s ≤ q.size) :
    let j := cutBlock b hpos s hs
    let f := fun (i : Fin q.size) => (if s ≤ i.val then j.castSucc else j.succ).succAbove (b i)
    PegGrid (splitPeg p j) q f ∧ ∀ i, (f i).val < j.val + 1 ↔ i.val < s := by
  intro j f
  have hm : Monotone b := monotone_iff_forall_lt.mpr h.1
  have hleft (i : Fin q.size) (hi : i.val < s) : b i ≤ j := by
    change b i ≤ cutBlock b hpos s hs
    simp only [cutBlock, show s ≠ 0 by omega, dite_false]
    exact hm (Fin.le_def.mpr (by simp only; omega))
  have hright (i : Fin q.size) (hi : s ≤ i.val) : j ≤ b i := by
    by_cases hz : s = 0
    · simp [j, cutBlock, hz, Fin.le_def]
    · change cutBlock b hpos s hs ≤ b i
      simp only [cutBlock, hz, dite_false]
      exact hm (Fin.le_def.mpr (by simp only; omega))
  have hf_eq (i : Fin q.size) : f i = if s ≤ i.val then (b i).succ else (b i).castSucc := by
    by_cases hi : s ≤ i.val
    · simpa only [f, ite_eq_left hi] using Fin.succAbove_castSucc_of_le j (b i) (hright i hi)
    · simpa only [f, ite_eq_right hi] using Fin.succAbove_succ_of_le j (b i) (hleft i (by omega))
  have hsrc (i : Fin q.size) : j.predAbove (f i) = b i := by
    rw [hf_eq]
    split_ifs with hi
    · exact Fin.predAbove_succ_of_le _ _ (hright i hi)
    · exact Fin.predAbove_castSucc_of_le _ _ (hleft i (by omega))
  have hf : Monotone f := by
    intro i i' hii
    have hbb := Fin.le_def.mp (hm hii)
    have hidx := Fin.le_def.mp hii
    simp only [hf_eq, Fin.le_def, apply_ite Fin.val, Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> omega
  have hspl := pegGrid_splitPeg p j (hp j)
  refine ⟨⟨fun _ _ hij => hf hij.le, fun i i' hne => ?_, fun i i' hii heq => ?_, fun i => ?_⟩,
    fun i => ?_⟩
  · by_cases hb : b i = b i'
    · have he := (hsrc i).trans (hb.trans (hsrc i').symm)
      rw [grid_cmp h hb, grid_cmp hspl he, hsrc]
      have hl : f i < f i' ↔ i < i' := by grind [Monotone]
      have hr : f i' < f i ↔ i' < i := by grind [Monotone]
      split_ifs <;> first | exact hl.symm | exact hr.symm
    · rw [h.2.1 i i' hb, hspl.2.1 (f i) (f i') (by simpa only [hsrc] using hb), hsrc, hsrc]
  · have hb := congrArg j.predAbove heq
    simpa only [splitPeg_mark, hsrc] using h.2.2.1 i i' hii (by simpa only [hsrc] using hb)
  · simpa only [splitPeg_mark, hsrc] using h.2.2.2 i
  · have hl := hleft i
    have hr := hright i
    simp only [Fin.le_def] at hl hr
    simp only [hf_eq, apply_ite Fin.val, Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> omega

/-! ### Clean inflations and maximality -/

/-- **A clean inflation takes at most one entry from each block.** Two entries of one block would
make an adjacent pair of consecutive values with the block's sign, a strip. -/
theorem le_of_clean_pegGrid {α q : Peg} {b : Fin q.size → Fin α.size} (hq : q.Clean)
    (h : PegGrid α q b) : q ≤ α := by
  obtain ⟨hmono, hord, hblock, hmark⟩ := h
  -- adjacent entries lie in different blocks
  have hadj : ∀ i : Fin q.size, ∀ hi : i.val + 1 < q.size, b i ≠ b ⟨i.val + 1, hi⟩ := by
    intro i hi hb
    set i' : Fin q.size := ⟨i.val + 1, hi⟩
    have hii : i < i' := Fin.lt_def.mpr (by simp [i'])
    have hc := hq i i' rfl
    -- the values of a block form an interval with no outside value between them
    have hbetween : ∀ z : Fin q.size, ∀ x y : Fin q.size, b x = b i → b y = b i →
        q.perm x < q.perm z → q.perm z < q.perm y → b z = b i := by
      intro z x y hx hy hxz hzy
      by_contra hz
      have h1 := (hord x z (by rw [hx]; exact Ne.symm hz)).mp hxz
      have h2 := (hord z y (by rw [hy]; exact hz)).mp hzy
      rw [hx] at h1
      rw [hy] at h2
      exact lt_asymm h1 h2
    -- within a block, the order of values is the order of positions (or its reverse)
    rcases hblock i i' hii hb with ⟨hm, hlt⟩ | ⟨hm, hlt⟩
    · have hcons : (q.perm i').val = (q.perm i).val + 1 := by
        by_contra hne
        have hlt' := Fin.lt_def.mp hlt
        set z := q.perm.symm ⟨(q.perm i).val + 1, by omega⟩
        have hz : (q.perm z).val = (q.perm i).val + 1 := by simp [z]
        have hbz := hbetween z i i' rfl hb.symm (Fin.lt_def.mpr (by omega))
          (Fin.lt_def.mpr (by omega))
        rcases Nat.lt_or_gt_of_ne (show z.val ≠ i.val from fun h' => by
          rw [show z = i from Fin.ext h'] at hz; omega) with hzi | hzi
        · rcases hblock z i (Fin.lt_def.mpr hzi) hbz with ⟨_, h3⟩ | ⟨hm', _⟩
          · exact absurd (Fin.lt_def.mp h3) (by omega)
          · rw [hbz, hm] at hm'; exact absurd hm' (by decide)
        · have hzi' : i'.val < z.val := by
            have : z.val ≠ i'.val := fun h' => by rw [show z = i' from Fin.ext h'] at hz; omega
            simp only [i'] at this ⊢; omega
          rcases hblock i' z (Fin.lt_def.mpr hzi') (by rw [hbz, hb]) with ⟨_, h3⟩ | ⟨hm', _⟩
          · exact absurd (Fin.lt_def.mp h3) (by omega)
          · rw [← hb, hm] at hm'; exact absurd hm' (by decide)
      rcases hc.1 hcons.symm with h | h
      · rcases hmark i with h' | h' <;> rw [h'] at h
        · exact absurd h (by decide)
        · rw [hm] at h; exact absurd h (by decide)
      · rcases hmark i' with h' | h' <;> rw [h'] at h
        · exact absurd h (by decide)
        · rw [← hb, hm] at h; exact absurd h (by decide)
    · have hcons : (q.perm i).val = (q.perm i').val + 1 := by
        by_contra hne
        have hlt' := Fin.lt_def.mp hlt
        set z := q.perm.symm ⟨(q.perm i').val + 1, by omega⟩
        have hz : (q.perm z).val = (q.perm i').val + 1 := by simp [z]
        have hbz := hbetween z i' i hb.symm rfl (Fin.lt_def.mpr (by omega))
          (Fin.lt_def.mpr (by omega))
        rcases Nat.lt_or_gt_of_ne (show z.val ≠ i.val from fun h' => by
          rw [show z = i from Fin.ext h'] at hz; omega) with hzi | hzi
        · rcases hblock z i (Fin.lt_def.mpr hzi) hbz with ⟨hm', _⟩ | ⟨_, h3⟩
          · rw [hbz, hm] at hm'; exact absurd hm' (by decide)
          · exact absurd (Fin.lt_def.mp h3) (by omega)
        · have hzi' : i'.val < z.val := by
            have : z.val ≠ i'.val := fun h' => by rw [show z = i' from Fin.ext h'] at hz; omega
            simp only [i'] at this ⊢; omega
          rcases hblock i' z (Fin.lt_def.mpr hzi') (by rw [hbz, hb]) with ⟨hm', _⟩ | ⟨_, h3⟩
          · rw [← hb, hm] at hm'; exact absurd hm' (by decide)
          · exact absurd (Fin.lt_def.mp h3) (by omega)
      rcases hc.2 hcons.symm with h | h
      · rcases hmark i with h' | h' <;> rw [h'] at h
        · exact absurd h (by decide)
        · rw [hm] at h; exact absurd h (by decide)
      · rcases hmark i' with h' | h' <;> rw [h'] at h
        · exact absurd h (by decide)
        · rw [← hb, hm] at h; exact absurd h (by decide)
  have hsm : ∀ i j : Fin q.size, i < j → b i < b j := by
    intro i j hij
    have hij' := Fin.lt_def.mp hij
    have hi1 : i.val + 1 < q.size := by have := j.isLt; omega
    have h1 : b i < b ⟨i.val + 1, hi1⟩ :=
      lt_of_le_of_ne (hmono _ _ (Fin.lt_def.mpr (by simp))) (hadj i hi1)
    rcases Nat.lt_or_ge (i.val + 1) j.val with h | h
    · exact lt_of_lt_of_le h1 (hmono _ _ (Fin.lt_def.mpr h))
    · have : (⟨i.val + 1, hi1⟩ : Fin q.size) = j := Fin.ext (by simp only; omega)
      rw [this] at h1
      exact h1
  change ∃ e : Fin q.size → Fin α.size, (∀ i j, i < j → e i < e j) ∧
    (∀ i j, α.perm (e i) < α.perm (e j) ↔ q.perm i < q.perm j) ∧
    ∀ i, q.mark i = 0 ∨ q.mark i = α.mark (e i)
  refine ⟨b, hsm, fun i j => ?_, hmark⟩
  by_cases hij : i = j
  · subst hij
    exact iff_of_false (lt_irrefl _) (lt_irrefl _)
  · have hb : b i ≠ b j := fun h => by
      rcases lt_trichotomy i j with h' | h' | h'
      · exact absurd h (ne_of_lt (hsm _ _ h'))
      · exact hij h'
      · exact absurd h.symm (ne_of_lt (hsm _ _ h'))
    exact (hord i j hb).symm

/-- The value at a position, `0` past the end. -/
@[expose] def pv (P : Peg) (x : ℕ) : ℕ := if h : x < P.size then (P.perm ⟨x, h⟩).val else 0

/-- The sign at a position, a dot past the end. -/
@[expose] def pm (P : Peg) (x : ℕ) : SignType := if h : x < P.size then P.mark ⟨x, h⟩ else 0

theorem peg_ext_pv {p q : Peg} (h : p.size = q.size) (hv : ∀ x, pv p x = pv q x)
    (hm : ∀ x, pm p x = pm q x) : p = q := by
  obtain ⟨n, σ, μ⟩ := p
  obtain ⟨n', σ', μ'⟩ := q
  simp only at h
  subst h
  have hσ : σ = σ' := Equiv.ext fun i => Fin.ext (by
    have := hv i.val
    simpa [pv, i.isLt] using this)
  have hμ : μ = μ' := funext fun i => by
    have := hm i.val
    simpa [pm, i.isLt] using this
  subst hσ hμ
  rfl

/-- An increasing map between initial segments of equal size, or into a smaller one, is the
identity on positions. -/
theorem emb_val {m n : ℕ} (e : Fin m → Fin n) (he : ∀ i j, i < j → e i < e j) (h : n ≤ m)
    (i : Fin m) : (e i).val = i.val := by
  have hinj : Function.Injective e := fun a b hab => by
    rcases lt_trichotomy a b with h' | h' | h'
    · exact absurd hab (ne_of_lt (he _ _ h'))
    · exact h'
    · exact absurd hab.symm (ne_of_lt (he _ _ h'))
  have hmn : m ≤ n := by simpa using Fintype.card_le_of_injective e hinj
  let e' : Fin m → Fin m := fun x => Fin.cast (by omega) (e x)
  have hsm : StrictMono e' := fun a b hab => by
    have := he a b hab
    simp only [e', Fin.lt_def, Fin.val_cast] at this ⊢
    exact this
  have := congrFun hsm.eq_id i
  simpa [e'] using congrArg Fin.val this

/-- Two pegs that are patterns of each other, one of them with no dots, are equal. -/
theorem eq_of_le_of_le {p α : Peg} (h1 : p ≤ α) (h2 : α ≤ p) (hα : ∀ i, α.mark i ≠ 0) :
    p = α := by
  obtain ⟨e, he, hv, hs⟩ := h1
  obtain ⟨f, hf, -, hs'⟩ := h2
  have hinj (m n : ℕ) (g : Fin m → Fin n) (hg : ∀ i j, i < j → g i < g j) : m ≤ n := by
    have : Function.Injective g := fun a b hab => by
      rcases lt_trichotomy a b with h' | h' | h'
      · exact absurd hab (ne_of_lt (hg _ _ h'))
      · exact h'
      · exact absurd hab.symm (ne_of_lt (hg _ _ h'))
    simpa using Fintype.card_le_of_injective g this
  have hsz : p.size = α.size := le_antisymm (hinj _ _ e he) (hinj _ _ f hf)
  have he' := emb_val e he hsz.ge
  have hf' := emb_val f hf hsz.le
  -- the values agree
  have hval : ∀ i : Fin p.size, (α.perm (e i)).val = (p.perm i).val := by
    let g : Fin p.size → Fin p.size := fun v => Fin.cast hsz.symm (α.perm (e (p.perm.symm v)))
    have hg : StrictMono g := fun a b hab => by
      have := (hv (p.perm.symm a) (p.perm.symm b)).mpr (by simpa using hab)
      simp only [g, Fin.lt_def, Fin.val_cast] at this ⊢
      exact this
    intro i
    have := congrArg Fin.val (congrFun hg.eq_id (p.perm i))
    simpa [g] using this
  refine peg_ext_pv hsz (fun x => ?_) (fun x => ?_)
  · unfold pv
    by_cases hx : x < p.size
    · rw [dite_eq_left hx, dite_eq_left (hsz ▸ hx)]
      have hex : e ⟨x, hx⟩ = ⟨x, hsz ▸ hx⟩ := Fin.ext (he' _)
      rw [← hval, hex]
    · rw [dite_eq_right hx, dite_eq_right (hsz ▸ hx)]
  · unfold pm
    by_cases hx : x < p.size
    · rw [dite_eq_left hx, dite_eq_left (hsz ▸ hx)]
      have hex : e ⟨x, hx⟩ = ⟨x, hsz ▸ hx⟩ := Fin.ext (he' _)
      have hfx : f ⟨x, hsz ▸ hx⟩ = ⟨x, hx⟩ := Fin.ext (hf' _)
      rcases hs' ⟨x, hsz ▸ hx⟩ with h | h
      · exact absurd h (hα _)
      · rw [h, hfx]
    · rw [dite_eq_right hx, dite_eq_right (hsz ▸ hx)]

end

end PegInflation

end ReversalPattern
