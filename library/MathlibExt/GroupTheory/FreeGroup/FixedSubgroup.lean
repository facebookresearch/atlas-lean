/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Finiteness
public import MathlibExt.GroupTheory.FixedSubgroupBasisLengthKourovka14Problem23
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.Set.Finite.List
import Mathlib.GroupTheory.Coset.Basic
import MathlibExt.GroupTheory.FreeGroupHyperbolic

/-!
# Finitely generated subgroups of free groups

The intersection of two finitely generated subgroups of a free group is finitely generated, and so
is the subgroup of the elements fixed by an automorphism of a free group of finite rank.
-/

section WordMetric

variable {ι : Type*} [DecidableEq ι]

/- The word distance. -/
private def gap (x y : FreeGroup ι) := FreeGroup.norm (x⁻¹ * y)

private theorem gap_symm (x y : FreeGroup ι) : gap x y = gap y x := by
  simpa [gap] using (show FreeGroup.norm (y⁻¹ * x)⁻¹ = _ from FreeGroup.norm_inv_eq)

private theorem norm_le_norm_add_gap (x y : FreeGroup ι) :
    FreeGroup.norm x ≤ FreeGroup.norm y + gap x y := by
  rw [gap_symm]
  simpa [gap] using FreeGroup.norm_mul_le y (y⁻¹ * x)

/- The elements `x` and `y` have a common prefix of length at least `r / 2`. -/
private def Shared (r : ℕ) (x y : FreeGroup ι) :=
  r + gap x y ≤ FreeGroup.norm x + FreeGroup.norm y

/- Free groups are `0`-hyperbolic, so sharing a prefix of a given length is transitive. -/
private theorem shared_trans {r : ℕ} {x y z : FreeGroup ι} (h : Shared r x y)
    (h' : Shared r y z) : Shared r x z := by
  let P : Group.Generators (FreeGroup ι) ι := ⟨FreeGroup.of, FreeGroup.closure_range_of _⟩
  let _ := P.normedGroup
  have hd (u v : FreeGroup ι) : dist u v = (gap u v : ℝ) := by
    rw [dist_eq_norm_inv_mul]
    refine congrArg Nat.cast (show P.wordLength (u⁻¹ * v) = FreeGroup.norm (u⁻¹ * v) from ?_)
    generalize u⁻¹ * v = w
    have eval (l : List (ι × Bool)) : P.wordProd l = FreeGroup.mk l := FreeGroup.lift_of_apply _
    apply le_antisymm
    · exact (P.wordLength_le_iff w).mpr ⟨w.toWord, le_rfl, (eval _).trans FreeGroup.mk_toWord⟩
    · obtain ⟨l, hl, rfl⟩ := P.exists_isGeodesic w
      rw [hl.eq, eval]
      exact FreeGroup.norm_mk_le
  have he := (MathlibExt.GroupTheory.HyperbolicGroupWanted.freeGroup_isDeltaHyperbolic_zero
    ι).2 1 x y z
  have h1 : ∀ a : FreeGroup ι, gap 1 a = FreeGroup.norm a := by simp [gap]
  simp only [Metric.gromovProduct_eq, hd, h1, sub_zero, min_le_iff] at he
  unfold Shared at *
  exact_mod_cast (show (r : ℝ) + gap x z ≤ (FreeGroup.norm x : ℝ) + FreeGroup.norm z by
    have hx : (r : ℝ) + gap x y ≤ (FreeGroup.norm x : ℝ) + FreeGroup.norm y := by exact_mod_cast h
    have hy : (r : ℝ) + gap y z ≤ (FreeGroup.norm y : ℝ) + FreeGroup.norm z := by exact_mod_cast h'
    rcases he with he | he <;> linarith)

/- A path from `1` to `y` with steps of length at most `L` through elements satisfying `P` comes
within `2 * L` of every element that lies between `1` and `y`. -/
private theorem reaches_near {m L : ℕ} {x y : FreeGroup ι} {P : FreeGroup ι → Prop}
    (hx : FreeGroup.norm x = m) (hy : m ≤ FreeGroup.norm y) (hxy : Shared (2 * m - L) x y)
    (hP : P 1)
    (h : Relation.ReflTransGen (fun u v => P v ∧ gap u v ≤ L) 1 y) :
    ∃ z, P z ∧ gap x z ≤ 2 * L := by
  have ht : ∃ z, P z ∧ FreeGroup.norm z ≤ m + L ∧ Shared (2 * m - L) y z := by
    clear hxy
    suffices P y ∧ (m ≤ FreeGroup.norm y →
        ∃ z, P z ∧ FreeGroup.norm z ≤ m + L ∧ Shared (2 * m - L) y z) from this.2 hy
    clear hy
    induction h with
    | refl =>
      exact ⟨hP, fun h => ⟨1, hP, by simp, by simp [Shared, gap] at *; omega⟩⟩
    | @tail u v _ h ih =>
      have htri : gap u v ≤ FreeGroup.norm u + FreeGroup.norm v := by
        simpa [gap] using FreeGroup.norm_mul_le u⁻¹ v
      obtain ⟨hv, hu⟩ := h
      refine ⟨hv, fun hm => ?_⟩
      by_cases hm' : m ≤ FreeGroup.norm u
      · obtain ⟨z, hz, hl, hs⟩ := ih.2 hm'
        exact ⟨z, hz, hl, shared_trans (by unfold Shared; rw [gap_symm]; omega) hs⟩
      · have ht := norm_le_norm_add_gap v u
        rw [gap_symm] at ht
        exact ⟨v, hv, by omega,
          by simp only [Shared, gap, inv_mul_cancel, FreeGroup.norm_one]; omega⟩
  obtain ⟨z, hz, hl, hs⟩ := ht
  have := shared_trans hxy hs
  unfold Shared at this
  exact ⟨z, hz, by omega⟩

private theorem norm_ball_finite [Finite ι] (R : ℕ) :
    {x : FreeGroup ι | FreeGroup.norm x ≤ R}.Finite := by
  apply ((List.finite_length_le (ι × Bool) R).image FreeGroup.mk).subset
  exact fun x hx => ⟨x.toWord, hx, FreeGroup.mk_toWord⟩

/- The element `z` is a prefix of `x`. -/
private def Along (x z : FreeGroup ι) := FreeGroup.norm z + gap z x ≤ FreeGroup.norm x

private theorem along_one (x : FreeGroup ι) : Along x 1 := by simp [Along, gap]

/- The prefix of length `j` of the reduced word of `x`. -/
private def pref (x : FreeGroup ι) (j : ℕ) : FreeGroup ι := FreeGroup.mk (x.toWord.take j)

private theorem reduced_take (x : FreeGroup ι) (j : ℕ) : FreeGroup.IsReduced (x.toWord.take j) :=
  FreeGroup.isReduced_toWord.infix (List.take_prefix j _).isInfix

private theorem pref_succ (x : FreeGroup ι) {j : ℕ} (hj : j < x.toWord.length) :
    pref x (j + 1) = pref x j * FreeGroup.mk [x.toWord[j]] := by
  rw [pref, pref, FreeGroup.mul_mk, List.take_add_one, List.getElem?_eq_getElem hj]
  rfl

private theorem along_pref (x : FreeGroup ι) (j : ℕ) : Along x (pref x j) := by
  have e : (pref x j)⁻¹ * x = FreeGroup.mk (x.toWord.drop j) := by
    rw [pref, inv_mul_eq_iff_eq_mul, FreeGroup.mul_mk, List.take_append_drop, FreeGroup.mk_toWord]
  have h1 := FreeGroup.norm_mk_le (L₁ := x.toWord.take j)
  have h2 := FreeGroup.norm_mk_le (L₁ := x.toWord.drop j)
  simp only [List.length_take, List.length_drop] at h1 h2
  rw [Along, gap, e, pref]
  change _ ≤ x.toWord.length
  omega

private theorem along_chain (x : FreeGroup ι) :
    Relation.ReflTransGen (fun u v => Along x v ∧ gap u v ≤ 1) 1 x := by
  have h : ∀ j ≤ x.toWord.length,
      Relation.ReflTransGen (fun u v => Along x v ∧ gap u v ≤ 1) 1 (pref x j) := by
    intro j
    induction j with
    | zero => intro _; rw [pref, List.take_zero, ← FreeGroup.one_eq_mk]
    | succ j ih =>
      intro hj
      refine (ih (by omega)).tail ⟨along_pref x _, ?_⟩
      rw [gap, pref_succ x hj, inv_mul_cancel_left]
      exact FreeGroup.norm_mk_le.trans le_rfl
  simpa [pref, FreeGroup.mk_toWord] using h _ le_rfl

end WordMetric

section PrefixCosets

variable {ι : Type*} [DecidableEq ι]

/- The cosets of the inverses of the prefixes of the elements of `H`. -/
private def PrefixCosets (H : Subgroup (FreeGroup ι)) : Set (FreeGroup ι ⧸ H) :=
  {z | ∃ x ∈ H, ∃ y : FreeGroup ι, Along x y ∧ (y⁻¹ : FreeGroup ι) = z}

/- A subgroup with finitely many cosets of prefixes is finitely generated: rewrite its elements
along their prefixes with coset representatives. -/
private theorem fg_of_prefixCosets [Finite ι] (H : Subgroup (FreeGroup ι))
    (h : (PrefixCosets H).Finite) : Group.FG H := by
  classical
  let δ := fun y : FreeGroup ι => ((y⁻¹ : FreeGroup ι) : FreeGroup ι ⧸ H)
  let r := fun t : FreeGroup ι ⧸ H => if t = δ 1 then (1 : FreeGroup ι) else t.out⁻¹
  let P := fun z => z * (r (δ z))⁻¹
  have hr (z : FreeGroup ι) : P z ∈ H := by
    have he : δ z = δ (r (δ z)) := by
      by_cases hz : δ z = δ 1
      · rw [hz]; simp [r]
      · simp only [r, ite_eq_right hz]
        exact (show (((z⁻¹ : FreeGroup ι) : FreeGroup ι ⧸ H)) = _ by
          simp [δ])
    have := QuotientGroup.eq.mp he
    simpa [P] using this
  let X := PrefixCosets H
  let Y := {z : FreeGroup ι | FreeGroup.norm z ≤ 1}
  let T := (fun t : (FreeGroup ι ⧸ H) × FreeGroup ι × (FreeGroup ι ⧸ H) =>
    r t.1 * t.2.1 * (r t.2.2)⁻¹) '' (X ×ˢ Y ×ˢ X)
  have ht : T.Finite := (h.prod ((norm_ball_finite 1).prod h)).image _
  let S := (H : Set (FreeGroup ι)) ∩ T
  apply Subgroup.isMulFG_iff_finite.mpr
  refine ⟨S, ht.subset Set.inter_subset_right, le_antisymm
    ((Subgroup.closure_le _).mpr Set.inter_subset_left) ?_⟩
  intro x hx
  have hf : ∀ y, Along x y → δ y ∈ X := fun y hy => ⟨x, hx, y, hy, rfl⟩
  have hw : ∀ y, Relation.ReflTransGen (fun u v => Along x v ∧ gap u v ≤ 1) 1 y →
      Along x y ∧ P y ∈ Subgroup.closure S := by
    intro y h'
    induction h' with
    | refl => exact ⟨along_one _, by simp [P, r]⟩
    | @tail u v _ e ih =>
      have hmem : (P u)⁻¹ * P v ∈ S := by
        refine ⟨H.mul_mem (H.inv_mem (hr u)) (hr v),
          ⟨δ u, u⁻¹ * v, δ v⟩, ⟨hf u ih.1, e.2, hf v e.1⟩, ?_⟩
        simp [P, mul_assoc]
      exact ⟨e.1, by simpa using (Subgroup.closure S).mul_mem ih.2 (Subgroup.subset_closure hmem)⟩
  have he : δ x = δ 1 := QuotientGroup.eq.mpr (by simpa using hx)
  simpa [P, r, he] using (hw x (along_chain x)).2

end PrefixCosets

section Intersection

variable {ι : Type*}

/- The elements of a finitely generated subgroup are reached from `1` inside the subgroup by steps
of bounded length. -/
private theorem bounded_steps [DecidableEq ι] {H : Subgroup (FreeGroup ι)} [Group.FG H] :
    ∃ L : ℕ, ∀ x ∈ H, Relation.ReflTransGen (fun u v => v ∈ H ∧ gap u v ≤ L) 1 x := by
  classical
  obtain ⟨S, hS⟩ := Subgroup.isMulFG_iff.mp (show IsMulFG H from inferInstance)
  let L := S.sup FreeGroup.norm
  let R := fun u v => v ∈ H ∧ gap u v ≤ L
  refine ⟨L, ?_⟩
  have ht {x y : FreeGroup ι} (hx : x ∈ H) (h : Relation.ReflTransGen R 1 y) :
      Relation.ReflTransGen R x (x * y) := by
    induction h with
    | refl => rw [mul_one]
    | tail _ e ih => exact ih.tail ⟨H.mul_mem hx e.1, by simpa [gap, mul_assoc] using e.2⟩
  have hs : ∀ y ∈ Subgroup.closure (↑S : Set (FreeGroup ι)),
      Relation.ReflTransGen R 1 y ∧ Relation.ReflTransGen R 1 y⁻¹ := by
    intro y hy
    induction hy using Subgroup.closure_induction with
    | one => simp only [inv_one]; exact ⟨.refl, .refl⟩
    | mem x hx =>
      have hx' : x ∈ H := hS ▸ Subgroup.subset_closure hx
      have hle : FreeGroup.norm x ≤ L := Finset.le_sup (f := FreeGroup.norm) hx
      exact ⟨.single ⟨hx', by simpa [gap] using hle⟩,
        .single ⟨H.inv_mem hx', by simpa [gap] using hle⟩⟩
    | mul x y hx hy ih ih' =>
      rw [hS] at hx hy
      rw [mul_inv_rev]
      exact ⟨ih.1.trans (ht hx ih'.1), ih'.2.trans (ht (H.inv_mem hy) ih.2)⟩
    | inv x _ ih => rw [inv_inv]; exact ih.symm
  rw [hS] at hs
  exact fun x hx => (hs x hx).1

private theorem prefixCosets_finite [Finite ι] [DecidableEq ι] (H : Subgroup (FreeGroup ι))
    [Group.FG H] : (PrefixCosets H).Finite := by
  obtain ⟨L, hL⟩ := bounded_steps (H := H)
  apply ((norm_ball_finite (ι := ι) (2 * L)).image
    (fun y : FreeGroup ι => (y : FreeGroup ι ⧸ H))).subset
  rintro _ ⟨x, hx, y, hy, rfl⟩
  unfold Along at hy
  obtain ⟨z, hz, hd⟩ := reaches_near (x := y) rfl (by omega)
    (by unfold Shared; omega) (P := fun v => v ∈ H) H.one_mem (hL x hx)
  exact ⟨y⁻¹ * z, hd, QuotientGroup.eq.mpr (by simpa [mul_assoc] using H.inv_mem hz)⟩

/-- **Reduced loops for a finitely generated subgroup of a free group of finite rank visit only
finitely many right cosets.** Let $F$ be free on a finite basis $X$ and $H$ a finitely generated
subgroup. For each $h \in H$ write $a_1 \cdots a_n$ for its reduced word in the basis and its
inverses. The right cosets $H a_1 \cdots a_i$, as $h$ ranges over $H$ and $0 \le i \le n$, form
a finite set. Each loop starts and ends at $H$, since the empty prefix represents the identity
and the full word represents $h$. The empty word visits only $H$, also when $X$ is empty.
The formal statement uses decidable equality on the finite basis to compute reduced words.

See also I. Kapovich and A. Myasnikov, Stallings foldings and subgroups of free groups,
Journal of Algebra 248 (2002), 608–668; arXiv:math/0202285v1 (not read; unverified).
This formalization makes no claim of independence or priority. -/
public theorem FreeGroup.finite_rightCosets_of_prefixes [Finite ι] [DecidableEq ι]
    (H : Subgroup (FreeGroup ι)) [Group.FG H] :
    {q : Quotient (QuotientGroup.rightRel H) | ∃ h ∈ H, ∃ i ≤ h.toWord.length,
      Quotient.mk (QuotientGroup.rightRel H) (FreeGroup.mk (h.toWord.take i)) = q}.Finite := by
  let e := QuotientGroup.quotientRightRelEquivQuotientLeftRel H
  apply ((prefixCosets_finite H).preimage e.injective.injOn).subset
  rintro _ ⟨h, hh, i, _, rfl⟩
  exact ⟨h, hh, _, along_pref h i, rfl⟩

private theorem fg_inf_of_finite [Finite ι] (H K : Subgroup (FreeGroup ι)) [Group.FG H]
    [Group.FG K] : Group.FG (H ⊓ K : Subgroup (FreeGroup ι)) := by
  classical
  apply fg_of_prefixCosets
  let f := Subgroup.quotientMapOfLE (show H ⊓ K ≤ H from inf_le_left)
  let g := Subgroup.quotientMapOfLE (show H ⊓ K ≤ K from inf_le_right)
  have hi : Function.Injective (fun x => (f x, g x)) := by
    intro x y h
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective y
    exact QuotientGroup.eq.mpr ⟨QuotientGroup.eq.mp (congrArg Prod.fst h),
      QuotientGroup.eq.mp (congrArg Prod.snd h)⟩
  apply (((prefixCosets_finite H).prod (prefixCosets_finite K)).preimage hi.injOn).subset
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact ⟨⟨x, hx.1, y, hy, rfl⟩, ⟨x, hx.2, y, hy, rfl⟩⟩

/- A finitely generated subgroup of a free group involves finitely many generators. -/
private theorem exists_finite_le_range (H : Subgroup (FreeGroup ι)) [Group.FG H] :
    ∃ A : Set ι, A.Finite ∧ H ≤ (FreeGroup.map ((↑) : A → ι)).range := by
  classical
  obtain ⟨S, hS⟩ := Subgroup.isMulFG_iff.mp (show IsMulFG H from inferInstance)
  let A := (S.biUnion fun x => (x.toWord.map Prod.fst).toFinset : Finset ι)
  refine ⟨A, A.finite_toSet, ?_⟩
  rw [← hS, Subgroup.closure_le]
  intro x hx
  have hA : ∀ l ∈ x.toWord, l.1 ∈ (A : Set ι) := fun l hl =>
    Finset.mem_biUnion.mpr ⟨x, hx, List.mem_toFinset.mpr (List.mem_map_of_mem hl)⟩
  refine ⟨FreeGroup.mk (x.toWord.attach.map fun l => (⟨l.1.1, hA l.1 l.2⟩, l.1.2)), ?_⟩
  rw [FreeGroup.map.mk, List.map_map]
  conv_rhs => rw [← FreeGroup.mk_toWord (x := x), ← List.attach_map_subtype_val x.toWord]
  rfl

/-- **Howson's theorem.** The intersection of two finitely generated subgroups of a free group, on
any set of generators, is finitely generated.

Source: A. G. Howson, On the intersection of finitely generated free groups, J. London Math. Soc.
29 (1954); formalized here. -/
public theorem FreeGroup.fg_inf (H K : Subgroup (FreeGroup ι)) [Group.FG H] [Group.FG K] :
    Group.FG (H ⊓ K : Subgroup (FreeGroup ι)) := by
  have : Group.FG (H ⊔ K : Subgroup (FreeGroup ι)) := by
    rw [Group.fg_iff_subgroup_fg] at *
    exact Subgroup.FG.sup ‹_› ‹_›
  obtain ⟨A, hA, hr⟩ := exists_finite_le_range (H ⊔ K)
  have : Finite A := hA
  let j := FreeGroup.map ((↑) : A → ι)
  have hj : Function.Injective j := FreeGroup.map_injective Subtype.val_injective
  have hc : ∀ M : Subgroup (FreeGroup ι), M ≤ j.range → Group.FG M → Group.FG (M.comap j) := by
    intro M hM h
    let e := (M.comap j).equivMapOfInjective j hj
    have : Group.FG ((M.comap j).map j) := by rwa [Subgroup.map_comap_eq_self hM]
    exact Group.fg_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
  have := hc H (le_sup_left.trans hr) inferInstance
  have := hc K (le_sup_right.trans hr) inferInstance
  have h := fg_inf_of_finite (H.comap j) (K.comap j)
  rw [← Subgroup.comap_inf] at h
  rw [← Subgroup.map_comap_eq_self (inf_le_left.trans (le_sup_left.trans hr) : H ⊓ K ≤ j.range)]
  let e := ((H ⊓ K).comap j).equivMapOfInjective j hj
  exact Group.fg_of_surjective (f := e.toMonoidHom) e.surjective

end Intersection

section Words

variable {ι : Type*}

/- Two words split at their longest common prefix. -/
private theorem exists_common_prefix {β : Type*} (l l' : List β) : ∃ u s s', l = u ++ s ∧
    l' = u ++ s' ∧ ∀ a b t t', s = a :: t → s' = b :: t' → a ≠ b := by
  classical
  induction l generalizing l' with
  | nil => exact ⟨[], [], l', rfl, rfl, by simp⟩
  | cons a l ih =>
    cases l' with
    | nil => exact ⟨[], a :: l, [], rfl, rfl, by simp⟩
    | cons b l' =>
      by_cases h : a = b
      · subst h
        obtain ⟨u, s, s', rfl, rfl, h3⟩ := ih l'
        exact ⟨a :: u, s, s', rfl, rfl, h3⟩
      · refine ⟨[], a :: l, b :: l', rfl, rfl, ?_⟩
        rintro _ _ _ _ ⟨rfl, _⟩ ⟨rfl, _⟩; exact h

private theorem reduced_invRev {l : List (ι × Bool)} (h : FreeGroup.IsReduced l) :
    FreeGroup.IsReduced (FreeGroup.invRev l) := by
  classical
  exact FreeGroup.IsReduced.of_reduce_eq (by rw [FreeGroup.reduce_invRev, h.reduce_eq])

/- If two reduced words do not start with the same letter, the inverse of the first followed by the
second is reduced. -/
private theorem reduced_inv_append {s s' : List (ι × Bool)} (h : FreeGroup.IsReduced s)
    (h' : FreeGroup.IsReduced s') (hne : ∀ a b t t', s = a :: t → s' = b :: t' → a ≠ b) :
    FreeGroup.IsReduced (FreeGroup.invRev s ++ s') := by
  cases s with
  | nil => simpa using h'
  | cons a t =>
    cases s' with
    | nil => simpa using reduced_invRev h
    | cons b t' =>
      have h1 := reduced_invRev h
      rw [FreeGroup.invRev_cons] at h1 ⊢
      refine FreeGroup.IsReduced.append_overlap h1 ?_ (by simp [FreeGroup.invRev])
      change FreeGroup.IsReduced ((a.1, !a.2) :: b :: t')
      rw [FreeGroup.isReduced_cons_cons]
      refine ⟨fun h2 => ?_, h'⟩
      have := hne a b t t' rfl rfl
      by_contra h3
      apply this
      refine Prod.ext h2 ?_
      revert h3
      change (!a.2) ≠ b.2 → a.2 = b.2
      cases a.2 <;> cases b.2 <;> simp

variable [DecidableEq ι]

/- The reduced words of `x`, `y` and `x⁻¹ * y`, split at the longest common prefix of the first
two. -/
private theorem exists_toWord_inv_mul (x y : FreeGroup ι) : ∃ u s s' : List (ι × Bool),
    x.toWord = u ++ s ∧ y.toWord = u ++ s' ∧ (x⁻¹ * y).toWord = FreeGroup.invRev s ++ s' := by
  obtain ⟨u, s, s', h1, h2, h3⟩ := exists_common_prefix x.toWord y.toWord
  refine ⟨u, s, s', h1, h2, ?_⟩
  have hs : FreeGroup.IsReduced s := (FreeGroup.isReduced_toWord (x := x)).infix
    ⟨u, [], by rw [List.append_nil, ← h1]⟩
  have hs' : FreeGroup.IsReduced s' := (FreeGroup.isReduced_toWord (x := y)).infix
    ⟨u, [], by rw [List.append_nil, ← h2]⟩
  have hx : x = FreeGroup.mk u * FreeGroup.mk s := by
    rw [FreeGroup.mul_mk, ← h1, FreeGroup.mk_toWord]
  have hy : y = FreeGroup.mk u * FreeGroup.mk s' := by
    rw [FreeGroup.mul_mk, ← h2, FreeGroup.mk_toWord]
  have he : x⁻¹ * y = FreeGroup.mk (FreeGroup.invRev s ++ s') := by
    rw [hx, hy, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk]; group
  rw [he, FreeGroup.toWord_mk, (reduced_inv_append hs hs' h3).reduce_eq]

/- Multiplying a reduced word on the right by a shorter element keeps its first letter. -/
private theorem head_mul_long {T : List (ι × Bool)} (hT : FreeGroup.IsReduced T)
    {u : FreeGroup ι} (hu : FreeGroup.norm u < T.length) :
    (FreeGroup.mk T * u).toWord.head? = T.head? := by
  obtain ⟨l, s, s', h1, h2, h3⟩ := exists_toWord_inv_mul (FreeGroup.mk T)⁻¹ u
  rw [FreeGroup.toWord_inv, FreeGroup.toWord_mk, hT.reduce_eq] at h1
  rw [inv_inv] at h3
  have hT' : T = FreeGroup.invRev s ++ FreeGroup.invRev l := by
    rw [← FreeGroup.invRev_invRev (L₁ := T), h1, FreeGroup.invRev_append]
  have hs : FreeGroup.invRev s ≠ [] := by
    intro h0
    have e := congrArg List.length hT'
    rw [h0, List.nil_append, FreeGroup.invRev_length] at e
    rw [FreeGroup.norm, h2, List.length_append] at hu
    omega
  obtain ⟨c, cs, hc⟩ := List.exists_cons_of_ne_nil hs
  rw [h3, hT', hc]
  simp

private theorem along_eq_pref {h z : FreeGroup ι} (hz : Along h z) :
    ∃ j ≤ h.toWord.length, z = pref h j := by
  obtain ⟨u, s, s', h1, h2, h3⟩ := exists_toWord_inv_mul z h
  have hs : s = [] := by
    have e1 := congrArg List.length h1
    have e2 := congrArg List.length h2
    have e3 := congrArg List.length h3
    rw [List.length_append] at e1 e2 e3
    rw [FreeGroup.invRev_length] at e3
    unfold Along gap FreeGroup.norm at hz
    exact List.eq_nil_of_length_eq_zero (by omega)
  rw [hs, List.append_nil] at h1
  refine ⟨u.length, by rw [h2]; simp, ?_⟩
  rw [pref, h2, List.take_left' rfl, ← h1, FreeGroup.mk_toWord]

end Words

section Displacement

variable {ι : Type*} [DecidableEq ι]

/- The inverse of a signed letter. -/
private def invL (d : ι × Bool) : ι × Bool := (d.1, !d.2)

/- The displacement `z⁻¹ * α z` of the prefix `z` of length `j` of `h`. -/
private def disp (α : MulAut (FreeGroup ι)) (h : FreeGroup ι) (j : ℕ) : FreeGroup ι :=
  (pref h j)⁻¹ * α (pref h j)

/- No cancellation between the last letter of `L` and the first letter of `s`. -/
private def Junc (L : List (ι × Bool)) (s : FreeGroup ι) : Prop :=
  ∀ x y, L.getLast? = some x → s.toWord.head? = some y → y ≠ invL x

/- Remove the first letter of a reduced word and append the image of that letter. -/
private def qstep (α : MulAut (FreeGroup ι)) (s : FreeGroup ι) : FreeGroup ι :=
  match s.toWord with
  | [] => 1
  | a :: T => FreeGroup.mk T * α (FreeGroup.mk [a])

private theorem junc_reduced {L : List (ι × Bool)} {s : FreeGroup ι} (hL : FreeGroup.IsReduced L)
    (hs : Junc L s) : FreeGroup.IsReduced (L ++ s.toWord) := by
  unfold FreeGroup.IsReduced
  rw [List.isChain_append]
  refine ⟨hL, FreeGroup.isReduced_toWord, fun x hx y hy hxy => ?_⟩
  by_contra hne
  apply hs x y hx hy
  rcases x with ⟨a, b⟩
  rcases y with ⟨a', b'⟩
  simp only at hxy hne
  subst hxy
  cases b <;> cases b' <;> simp_all [invL]

private theorem junc_mul {L : List (ι × Bool)} {s : FreeGroup ι} (hL : FreeGroup.IsReduced L)
    (hs : Junc L s) : (FreeGroup.mk L * s).toWord = L ++ s.toWord := by
  conv_lhs => rw [← FreeGroup.mk_toWord (x := s)]
  rw [FreeGroup.mul_mk, FreeGroup.toWord_mk, (junc_reduced hL hs).reduce_eq]

omit [DecidableEq ι] in
private theorem reduced_adj {L : List (ι × Bool)} (hL : FreeGroup.IsReduced L) {i : ℕ}
    (hi : i + 1 < L.length) : L[i + 1] ≠ invL L[i] := by
  intro he
  have hc := List.isChain_iff_getElem.mp hL i hi
  rw [he] at hc
  simp [invL] at hc

omit [DecidableEq ι] in
private theorem take_getLast? {L : List (ι × Bool)} {j : ℕ} (hj : j < L.length) :
    (L.take (j + 1)).getLast? = some L[j] := by
  rw [List.getLast?_eq_getElem?]
  simp [hj]

private theorem disp_zero (α : MulAut (FreeGroup ι)) (h : FreeGroup ι) : disp α h 0 = 1 := by
  simp [disp, pref, ← FreeGroup.one_eq_mk]

private theorem disp_end {α : MulAut (FreeGroup ι)} {h : FreeGroup ι} (hh : α h = h) :
    disp α h h.toWord.length = 1 := by
  simp [disp, pref, FreeGroup.mk_toWord, hh]

private theorem disp_succ (α : MulAut (FreeGroup ι)) (h : FreeGroup ι) {j : ℕ}
    (hj : j < h.toWord.length) : disp α h (j + 1) =
      (FreeGroup.mk [h.toWord[j]])⁻¹ * disp α h j * α (FreeGroup.mk [h.toWord[j]]) := by
  rw [disp, disp, pref_succ h hj, map_mul]
  group

private theorem disp_succ_norm (α : MulAut (FreeGroup ι)) (h : FreeGroup ι) {M j : ℕ}
    (hM : ∀ a, FreeGroup.norm (α (FreeGroup.mk [a])) ≤ M) (hj : j < h.toWord.length) :
    FreeGroup.norm (disp α h (j + 1)) ≤ FreeGroup.norm (disp α h j) + 1 + M := by
  rw [disp_succ α h hj]
  have h1 := FreeGroup.norm_mul_le ((FreeGroup.mk [h.toWord[j]])⁻¹ * disp α h j)
    (α (FreeGroup.mk [h.toWord[j]]))
  have h2 := FreeGroup.norm_mul_le (FreeGroup.mk [h.toWord[j]])⁻¹ (disp α h j)
  have h3 : FreeGroup.norm (FreeGroup.mk [h.toWord[j]])⁻¹ ≤ 1 := by
    rw [FreeGroup.norm_inv_eq]; exact FreeGroup.norm_mk_le.trans (by simp)
  have h4 := hM h.toWord[j]
  omega

/- If the displacement of a prefix of `h` is long and does not cancel with the prefix, while the
image of the prefix stays close to a prefix of `h`, then the next letter of `h` is the first letter
of the displacement. -/
private theorem forced {α : MulAut (FreeGroup ι)} {h : FreeGroup ι} {A j k : ℕ}
    (hj : j < h.toWord.length) (hA : gap (α (pref h j)) (pref h k) ≤ A)
    (hlong : A < FreeGroup.norm (disp α h j)) (hJ : Junc (h.toWord.take j) (disp α h j)) :
    (disp α h j).toWord.head? = h.toWord[j]? := by
  have he : (α (pref h j)).toWord = h.toWord.take j ++ (disp α h j).toWord := by
    rw [show α (pref h j) = pref h j * disp α h j from (mul_inv_cancel_left _ _).symm]
    exact junc_mul (reduced_take h j) hJ
  obtain ⟨u, t, t', h1, h2, h3⟩ := exists_toWord_inv_mul (α (pref h j)) (pref h k)
  rw [pref, FreeGroup.toWord_mk, (reduced_take h k).reduce_eq] at h2
  have hu : j < u.length := by
    have e1 := congrArg List.length (he.symm.trans h1)
    have e3 := congrArg List.length h3
    simp only [List.length_append, List.length_take, FreeGroup.invRev_length] at e1 e3
    unfold gap FreeGroup.norm at hA
    unfold FreeGroup.norm at hlong
    omega
  have hk : j < k := by
    have e2 := congrArg List.length h2
    simp only [List.length_append, List.length_take] at e2
    omega
  have e1 : (α (pref h j)).toWord[j]? = u[j]? := by rw [h1]; exact List.getElem?_append_left hu
  have e2 : (h.toWord.take k)[j]? = u[j]? := by rw [h2]; exact List.getElem?_append_left hu
  rw [he, List.getElem?_append_right (by simp)] at e1
  rw [List.getElem?_take, ite_eq_left hk] at e2
  rw [List.head?_eq_getElem?, e2, ← e1]
  simp [Nat.min_eq_left hj.le]

/- Such a displacement determines the next one, which again does not cancel with its prefix. -/
private theorem next_disp {α : MulAut (FreeGroup ι)} {h : FreeGroup ι} {A M j : ℕ}
    (hA : ∃ k, gap (α (pref h j)) (pref h k) ≤ A)
    (hM : ∀ a, FreeGroup.norm (α (FreeGroup.mk [a])) ≤ M) (hj : j < h.toWord.length)
    (hlong : A + M + 1 < FreeGroup.norm (disp α h j))
    (hJ : Junc (h.toWord.take j) (disp α h j)) :
    disp α h (j + 1) = qstep α (disp α h j) ∧
      Junc (h.toWord.take (j + 1)) (disp α h (j + 1)) := by
  obtain ⟨k, hk⟩ := hA
  have hf := forced hj hk (by omega) hJ
  obtain ⟨a, T, hT⟩ : ∃ a T, (disp α h j).toWord = a :: T := by
    cases e : (disp α h j).toWord with
    | nil => simp [FreeGroup.norm, e] at hlong
    | cons a T => exact ⟨a, T, rfl⟩
  have ha : a = h.toWord[j] := by
    rw [hT, List.getElem?_eq_getElem hj] at hf
    simpa using hf
  have hq : qstep α (disp α h j) = FreeGroup.mk T * α (FreeGroup.mk [a]) := by
    simp [qstep, hT]
  have hstep : disp α h (j + 1) = qstep α (disp α h j) := by
    have hs : disp α h j = FreeGroup.mk [a] * FreeGroup.mk T := by
      rw [FreeGroup.mul_mk, List.singleton_append, ← hT, FreeGroup.mk_toWord]
    rw [hq, disp_succ α h hj, ← ha, hs, inv_mul_cancel_left]
  refine ⟨hstep, ?_⟩
  have hred : FreeGroup.IsReduced (a :: T) := hT ▸ FreeGroup.isReduced_toWord
  have hTred : FreeGroup.IsReduced T := hred.infix ⟨[a], [], by simp⟩
  have hlen : FreeGroup.norm (α (FreeGroup.mk [a])) < T.length := by
    have : FreeGroup.norm (disp α h j) = T.length + 1 := by simp [FreeGroup.norm, hT]
    have := hM a
    omega
  intro x y hx hy
  rw [take_getLast? hj] at hx
  have hxa : x = a := by rw [ha]; exact (Option.some.inj hx).symm
  rw [hstep, hq, head_mul_long hTred hlen] at hy
  cases T with
  | nil => simp at hlen
  | cons b T =>
    rw [(Option.some.inj hy).symm, hxa]
    exact reduced_adj hred (i := 0) (by simp)

/- A long displacement whose first letter cancels the end of its prefix keeps doing so. -/
private theorem bwd_next {α : MulAut (FreeGroup ι)} {h : FreeGroup ι} {M j : ℕ}
    (hM : ∀ a, FreeGroup.norm (α (FreeGroup.mk [a])) ≤ M) (hj : j < h.toWord.length)
    (hb : ¬ Junc (h.toWord.take j) (disp α h j)) (hlong : M < FreeGroup.norm (disp α h j)) :
    ¬ Junc (h.toWord.take (j + 1)) (disp α h (j + 1)) := by
  unfold Junc at hb
  push Not at hb
  obtain ⟨x, y, hx, hy, hxy⟩ := hb
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0; simp at hx
    · exact ⟨j - 1, by omega⟩
  set H := h.toWord
  set a := H[i + 1]
  have hx' : x = H[i] := by
    rw [take_getLast? (by omega)] at hx
    exact (Option.some.inj hx).symm
  have hdd : ∀ c : ι × Bool, invL (invL c) = c := by
    intro c; simp [invL]
  have hya : y ≠ invL (invL a) := by
    rw [hxy, hx', hdd]
    intro he
    exact reduced_adj (L := H) FreeGroup.isReduced_toWord (i := i) hj he.symm
  have hJ : Junc [invL a] (disp α h (i + 1)) := by
    intro x' y' hx'' hy'
    simp only [List.getLast?_singleton, Option.some.injEq] at hx''
    rw [hy] at hy'
    obtain rfl := Option.some.inj hy'
    rw [← hx'']
    exact hya
  have hinv : (FreeGroup.mk [a])⁻¹ = FreeGroup.mk [invL a] := by
    rw [FreeGroup.inv_mk]; simp [FreeGroup.invRev, invL]
  have hw := junc_mul (L := [invL a]) FreeGroup.IsReduced.singleton hJ
  have hlen : FreeGroup.norm (α (FreeGroup.mk [a])) <
      ([invL a] ++ (disp α h (i + 1)).toWord).length := by
    have := hM a
    simp only [List.length_append, List.length_singleton]
    change _ < 1 + FreeGroup.norm (disp α h (i + 1))
    omega
  have hred : FreeGroup.IsReduced ([invL a] ++ (disp α h (i + 1)).toWord) :=
    junc_reduced FreeGroup.IsReduced.singleton hJ
  intro hJ'
  have hhead : (disp α h (i + 1 + 1)).toWord.head? = some (invL a) := by
    rw [disp_succ α h hj, hinv,
      ← FreeGroup.mk_toWord (x := FreeGroup.mk [_] * disp α h (i + 1)), hw,
      head_mul_long hred hlen]
    simp
  exact hJ' a (invL a) (take_getLast? hj) hhead rfl

/- Along a run of long displacements that do not cancel with their prefixes, the displacements
follow the orbit of the first one under `qstep`. -/
private theorem run_orbit {α : MulAut (FreeGroup ι)} {h : FreeGroup ι} {A M : ℕ}
    (hA : ∀ j, ∃ k, gap (α (pref h j)) (pref h k) ≤ A)
    (hM : ∀ a, FreeGroup.norm (α (FreeGroup.mk [a])) ≤ M) {j₀ : ℕ} :
    ∀ k, j₀ < k → k ≤ h.toWord.length →
      (∀ k', j₀ < k' → k' < k →
        A + M + 1 < FreeGroup.norm (disp α h k') ∧ Junc (h.toWord.take k') (disp α h k')) →
      disp α h k = (qstep α)^[k - j₀ - 1] (disp α h (j₀ + 1)) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    intro hkn hrun
    rcases Nat.lt_or_ge j₀ k with hlt | hge
    · obtain ⟨hl, hJ⟩ := hrun k hlt (by omega)
      rw [(next_disp (hA k) hM (by omega) hl hJ).1,
        ih hlt (by omega) fun k' h1 h2 => hrun k' h1 (by omega),
        show k + 1 - j₀ - 1 = (k - j₀ - 1) + 1 by omega, Function.iterate_succ_apply']
    · have : k = j₀ := by omega
      subst this
      simp

/- If the displacement of a proper prefix of a fixed word cancels with the prefix, it is also a
displacement for the inverse word, where it does not cancel. -/
private theorem disp_reverse {α : MulAut (FreeGroup ι)} {h : FreeGroup ι} (hh : α h = h) {j : ℕ}
    (hj1 : 1 ≤ j) (hj : j < h.toWord.length) (hb : ¬ Junc (h.toWord.take j) (disp α h j)) :
    disp α h⁻¹ (h.toWord.length - j) = disp α h j ∧
      Junc ((h⁻¹).toWord.take (h.toWord.length - j)) (disp α h⁻¹ (h.toWord.length - j)) := by
  set H := h.toWord with hH
  have htake : (h⁻¹).toWord.take (H.length - j) = FreeGroup.invRev (H.drop j) := by
    rw [FreeGroup.toWord_inv, FreeGroup.invRev, FreeGroup.invRev, List.take_reverse,
      List.length_map, List.map_drop]
    rw [← hH]
    congr 2
    omega
  have hpref : pref h⁻¹ (H.length - j) = h⁻¹ * pref h j := by
    rw [pref, htake, ← FreeGroup.inv_mk, pref, inv_eq_iff_eq_inv, mul_inv_rev, inv_inv,
      eq_inv_mul_iff_mul_eq, FreeGroup.mul_mk, List.take_append_drop, FreeGroup.mk_toWord]
  have hdisp : disp α h⁻¹ (H.length - j) = disp α h j := by
    rw [disp, hpref, disp, map_mul, map_inv, hh]
    group
  refine ⟨hdisp, ?_⟩
  rw [hdisp, htake]
  intro x y hx hy
  -- the head of the displacement is the inverse of the last letter of the prefix
  have hb' : ∃ a b, (H.take j).getLast? = some a ∧ (disp α h j).toWord.head? = some b ∧
      b = invL a := by
    by_contra hne
    apply hb
    intro a b ha hb2 heq
    exact hne ⟨a, b, ha, hb2, heq⟩
  obtain ⟨a, b, ha, hb2, hab⟩ := hb'
  rw [hy] at hb2
  obtain rfl := Option.some.inj hb2
  have hred : FreeGroup.IsReduced H := FreeGroup.isReduced_toWord
  have ha' : a = H[j - 1] := by
    rw [List.getLast?_eq_getElem?, List.length_take, Nat.min_eq_left hj.le,
      List.getElem?_take, ite_eq_left (by omega), List.getElem?_eq_getElem (by omega)] at ha
    exact (Option.some.inj ha).symm
  have hx' : x = invL H[j] := by
    rw [FreeGroup.invRev, List.getLast?_reverse, List.head?_map, List.head?_drop,
      List.getElem?_eq_getElem hj] at hx
    simpa [invL] using (Option.some.inj hx).symm
  have hadj := reduced_adj hred (i := j - 1) (by omega)
  have e : j - 1 + 1 = j := by omega
  simp only [e] at hadj
  rw [hab, ha', hx']
  intro hcontra
  apply hadj
  have := congrArg invL hcontra
  simp only [invL, Bool.not_not, Prod.mk.eta] at this
  rw [this]
  simp [invL]

variable [Finite ι]

private theorem image_norm_bound (α : MulAut (FreeGroup ι)) (R : ℕ) :
    ∃ L : ℕ, ∀ x, FreeGroup.norm x ≤ R → FreeGroup.norm (α x) ≤ L := by
  obtain ⟨L, hL⟩ := ((norm_ball_finite (ι := ι) R).image (fun x => FreeGroup.norm (α x))).bddAbove
  exact ⟨L, fun x hx => hL (Set.mem_image_of_mem _ hx)⟩

/- The images of the prefixes of the fixed words stay close to prefixes of the same words. -/
private theorem image_near_pref (α : MulAut (FreeGroup ι)) : ∃ A : ℕ, ∀ h, α h = h → ∀ j,
    ∃ k, gap (α (pref h j)) (pref h k) ≤ A := by
  obtain ⟨L, hL⟩ := image_norm_bound α⁻¹ 1
  obtain ⟨A, hA⟩ := image_norm_bound α (2 * L)
  refine ⟨A, fun h hh j => ?_⟩
  have hp : ∀ x, Relation.ReflTransGen (fun u v => Along h v ∧ gap u v ≤ 1) 1 x →
      Relation.ReflTransGen (fun u v => Along h (α v) ∧ gap u v ≤ L) 1 (α⁻¹ x) := by
    intro x hwalk
    induction hwalk with
    | refl => rw [map_one]
    | @tail u v _ e ih =>
      refine ih.tail ⟨by rw [MulAut.apply_inv_self]; exact e.1, ?_⟩
      simpa [gap] using hL _ e.2
  have hw := hp h (along_chain h)
  rw [show α⁻¹ h = h by rw [MulAut.inv_apply, MulEquiv.symm_apply_eq, hh]] at hw
  have hz := along_pref h j
  unfold Along at hz
  obtain ⟨w, hw, hd⟩ := reaches_near (x := pref h j) rfl (by omega) (by unfold Shared; omega)
    (by rw [map_one]; exact along_one _) hw
  obtain ⟨k, -, he⟩ := along_eq_pref hw
  refine ⟨k, ?_⟩
  rw [← he, gap, ← map_inv, ← map_mul]
  exact hA _ hd

/- Displacements that do not cancel with their prefixes are bounded uniformly along all fixed
words. -/
private theorem fwd_bound (α : MulAut (FreeGroup ι)) : ∃ B : ℕ, ∀ h, α h = h →
    ∀ i ≤ h.toWord.length, Junc (h.toWord.take i) (disp α h i) →
      FreeGroup.norm (disp α h i) ≤ B := by
  classical
  obtain ⟨A, hA⟩ := image_near_pref α
  obtain ⟨M, hM⟩ : ∃ M, ∀ a : ι × Bool, FreeGroup.norm (α (FreeGroup.mk [a])) ≤ M := by
    obtain ⟨M, hM⟩ := image_norm_bound α 1
    exact ⟨M, fun a => hM _ (FreeGroup.norm_mk_le.trans (by simp))⟩
  set K := A + M + 1 with hKdef
  let traj : FreeGroup ι → ℕ → FreeGroup ι := fun s k => (qstep α)^[k] s
  let good : FreeGroup ι → Prop := fun s => ∃ e, FreeGroup.norm (traj s e) ≤ K
  let bnd : FreeGroup ι → ℕ := fun s => if hg : good s then
    (Finset.range (Nat.find hg + 1)).sup (fun k => FreeGroup.norm (traj s k)) else 0
  obtain ⟨B, hB⟩ := ((norm_ball_finite (ι := ι) (K + 1 + M)).image bnd).bddAbove
  refine ⟨max K B, fun h hh i hi hJ => ?_⟩
  by_cases hs : FreeGroup.norm (disp α h i) ≤ K
  · exact le_max_of_le_left hs
  apply le_max_of_le_right
  push Not at hs
  -- the last position up to `i` where the displacement is short or cancels
  let P : ℕ → Prop := fun j =>
    FreeGroup.norm (disp α h j) ≤ K ∨ ¬ Junc (h.toWord.take j) (disp α h j)
  have hP0 : P 0 := Or.inl (by rw [disp_zero]; simp)
  set j₀ := Nat.findGreatest P i with hj₀def
  have hj₀ : P j₀ := Nat.findGreatest_spec (Nat.zero_le i) hP0
  have hj₀i : j₀ ≤ i := Nat.findGreatest_le i
  have hnot : ∀ k, j₀ < k → k ≤ i → ¬ P k := fun k h1 h2 => Nat.findGreatest_is_greatest h1 h2
  have hlongfwd : ∀ k, ¬ P k → K < FreeGroup.norm (disp α h k) ∧
      Junc (h.toWord.take k) (disp α h k) := by
    intro k hk
    simp only [P, not_or, not_not, not_le] at hk
    exact hk
  have hj₀lt : j₀ < i := by
    refine hj₀i.lt_of_ne fun h1 => ?_
    rw [h1] at hj₀
    rcases hj₀ with h2 | h2
    · omega
    · exact h2 hJ
  have hshort : FreeGroup.norm (disp α h j₀) ≤ K := by
    by_contra hle
    rcases hj₀ with h1 | h1
    · exact hle h1
    · exact bwd_next hM (by omega) h1 (by omega)
        (hlongfwd _ (hnot (j₀ + 1) (by omega) (by omega))).2
  have hball : FreeGroup.norm (disp α h (j₀ + 1)) ≤ K + 1 + M := by
    have := disp_succ_norm α h hM (j := j₀) (by omega)
    omega
  set s₀ := disp α h (j₀ + 1) with hs₀
  -- the run ends before the end of the word
  have hex : ∃ k, j₀ < k ∧ k ≤ h.toWord.length ∧ P k :=
    ⟨h.toWord.length, by omega, le_rfl, Or.inl (by rw [disp_end hh]; simp)⟩
  set j₁ := Nat.find hex with hj₁def
  obtain ⟨hj₁a, hj₁b, hj₁c⟩ := Nat.find_spec hex
  have hmin : ∀ k, j₀ < k → k < j₁ → ¬ P k := by
    intro k h1 h2 hk
    exact Nat.find_min hex h2 ⟨h1, by omega, hk⟩
  have hj₁i : i < j₁ := by
    by_contra hc
    push Not at hc
    exact hnot j₁ hj₁a hc hj₁c
  have horb : ∀ k, j₀ < k → k ≤ j₁ → disp α h k = traj s₀ (k - j₀ - 1) := fun k h1 h2 =>
    run_orbit (hA h hh) hM k h1 (by omega) fun k' h3 h4 => hlongfwd k' (hmin k' h3 (by omega))
  have hend : FreeGroup.norm (traj s₀ (j₁ - j₀ - 1)) ≤ K := by
    rw [← horb j₁ hj₁a le_rfl]
    rcases hj₁c with h1 | h1
    · exact h1
    · exfalso
      obtain ⟨hl, hJ'⟩ := hlongfwd (j₁ - 1) (hmin _ (by omega) (by omega))
      have := (next_disp (hA h hh (j₁ - 1)) hM (by omega) hl hJ').2
      rw [show j₁ - 1 + 1 = j₁ by omega] at this
      exact h1 this
  have hgood : good s₀ := ⟨_, hend⟩
  have hfind : i - j₀ - 1 < Nat.find hgood + 1 := by
    by_contra hc
    push Not at hc
    have hle := Nat.find_spec hgood
    have hk : j₀ < Nat.find hgood + j₀ + 1 := by omega
    have := (hlongfwd _ (hnot (Nat.find hgood + j₀ + 1) hk (by omega))).1
    rw [horb _ hk (by omega), show Nat.find hgood + j₀ + 1 - j₀ - 1 = Nat.find hgood by omega]
      at this
    omega
  have hval : FreeGroup.norm (disp α h i) ≤ bnd s₀ := by
    rw [horb i hj₀lt hj₁i.le]
    simp only [bnd, hgood, ↓reduceDIte]
    exact Finset.le_sup (f := fun k => FreeGroup.norm (traj s₀ k)) (Finset.mem_range.mpr hfind)
  exact hval.trans (hB ⟨s₀, hball, rfl⟩)

private theorem displacement_bound (α : MulAut (FreeGroup ι)) :
    ∃ R, ∀ h z, α h = h → Along h z → gap z (α z) ≤ R := by
  obtain ⟨B, hB⟩ := fwd_bound α
  refine ⟨B, fun h z hh hz => ?_⟩
  obtain ⟨j, hj, rfl⟩ := along_eq_pref hz
  change FreeGroup.norm (disp α h j) ≤ B
  by_cases hJ : Junc (h.toWord.take j) (disp α h j)
  · exact hB h hh j hj hJ
  by_cases hs : disp α h j = 1
  · rw [hs]; simp
  have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr fun h0 => hs (h0 ▸ disp_zero α h)
  have hjn : j < h.toWord.length := hj.lt_of_ne fun h0 => hs (h0 ▸ disp_end hh)
  obtain ⟨e1, e2⟩ := disp_reverse hh hj1 hjn hJ
  have hlen : (h⁻¹).toWord.length = h.toWord.length := by
    rw [FreeGroup.toWord_inv, FreeGroup.invRev_length]
  have := hB h⁻¹ (by rw [map_inv, hh]) (h.toWord.length - j) (by rw [hlen]; omega) e2
  rwa [e1] at this

omit [DecidableEq ι] in
private theorem fg_eqLocus_id (α : MulAut (FreeGroup ι)) :
    Group.FG (α.toMonoidHom.eqLocus (MonoidHom.id (FreeGroup ι))) := by
  classical
  set H := α.toMonoidHom.eqLocus (MonoidHom.id (FreeGroup ι)) with hH
  have hmem : ∀ x, x ∈ H ↔ α x = x := fun _ => Iff.rfl
  obtain ⟨R, hR⟩ := displacement_bound α
  let f : FreeGroup ι ⧸ H → FreeGroup ι :=
    Quotient.lift (fun g => g * α g⁻¹) fun a b hab => by
      have h := (hmem _).mp (QuotientGroup.leftRel_apply.mp hab)
      rw [map_mul, map_inv, inv_mul_eq_iff_eq_mul] at h
      simp only [map_inv, h]
      group
  have hf : Function.Injective f := by
    intro x y h
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    refine QuotientGroup.eq.mpr ((hmem _).mpr ?_)
    have h' : a * α a⁻¹ = b * α b⁻¹ := h
    rw [map_inv, map_inv] at h'
    rw [map_mul, map_inv, inv_mul_eq_iff_eq_mul]
    calc α b = (b * (α b)⁻¹)⁻¹ * b := by group
      _ = α a * (a⁻¹ * b) := by rw [← h']; group
  apply fg_of_prefixCosets
  refine ((norm_ball_finite R).preimage hf.injOn).subset ?_
  rintro _ ⟨x, hx, y, hy, rfl⟩
  have h : FreeGroup.norm (y⁻¹ * α y) ≤ R := hR x y hx hy
  change FreeGroup.norm (y⁻¹ * α y⁻¹⁻¹) ≤ R
  rwa [inv_inv]

end Displacement

open MathlibExt.GroupTheory.FixedSubgroupBasisLengthKourovka14Problem23Wanted in
/-- **Fixed subgroups of automorphisms are finitely generated.** The subgroup of the elements fixed
by an automorphism of a free group of finite rank is finitely generated.

Source: S. M. Gersten, Fixed points of automorphisms of free groups, Adv. Math. 64 (1987); proofs
also by R. Z. Goldstein and E. C. Turner, Bull. London Math. Soc. 18 (1986), and D. Cooper,
J. Algebra 111 (1987); formalized here. -/
public theorem FreeGroup.fg_fixedSubgroup {n : ℕ} (α : MulAut (FreeGroup (Fin n))) :
    Group.FG (fixedSubgroup α) :=
  fg_eqLocus_id α
