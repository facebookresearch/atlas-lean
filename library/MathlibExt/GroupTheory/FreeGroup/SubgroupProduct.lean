/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.FreeGroup.Reduce
import MathlibExt.GroupTheory.FreeGroup.ResiduallyFinite

/-!
# Products of two finitely generated subgroups of a free group

An element of a free group that is not a product of an element of `H` and an element of `K`, for
finitely generated subgroups `H` and `K`, can be separated from all these products in a finite
group.
-/

open FreeGroup.FiniteTrace

universe u

section Coloring

variable {ι X Y : Type*}

/- The action of a generator on the points of `X` with a function on `Y`, twisted by `c`. -/
private def colorAction (σ : Equiv.Perm X) (τ : Equiv.Perm Y) (c : X → Y → ZMod 2) :
    Equiv.Perm (X × (Y → ZMod 2)) where
  toFun p := (σ p.1, fun y => p.2 (τ.symm y) + c p.1 (τ.symm y))
  invFun p := (σ.symm p.1, fun y => p.2 (τ y) - c (σ.symm p.1) y)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

/- The action of a generator on the points of `Y` with a function on `X`, twisted by `c`. -/
private def colorActionR (σ : Equiv.Perm X) (τ : Equiv.Perm Y) (c : X → Y → ZMod 2) :
    Equiv.Perm (Y × (X → ZMod 2)) where
  toFun p := (τ p.1, fun x => p.2 (σ.symm x) + c (σ.symm x) p.1)
  invFun p := (τ.symm p.1, fun x => p.2 (σ x) - c x (τ.symm p.1))
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

/- The colour of a pair, which both actions preserve. -/
private def edgeColor (p : X × (Y → ZMod 2)) (q : Y × (X → ZMod 2)) : ZMod 2 :=
  p.2 q.1 - q.2 p.1

private theorem preserves_color (σ : ι → Equiv.Perm X) (τ : ι → Equiv.Perm Y)
    (c : ι → X → Y → ZMod 2) (w : FreeGroup ι) :
    ∀ p q, edgeColor (FreeGroup.lift (fun i => colorAction (σ i) (τ i) (c i)) w p)
      (FreeGroup.lift (fun i => colorActionR (σ i) (τ i) (c i)) w q) = edgeColor p q := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of i => intro p q; simp [edgeColor, colorAction, colorActionR]
  | inv_of i ih =>
    intro p q
    rw [map_inv, map_inv]
    simpa using (ih ((colorAction (σ i) (τ i) (c i))⁻¹ p)
      ((colorActionR (σ i) (τ i) (c i))⁻¹ q)).symm
  | mul a b ha hb =>
    intro p q
    rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ha, hb]

/- If permutations of `W` extend the action on the points of a finite set `S`, placed in `W` by
`j`, then a walk that stays in `S` has the expected end in `W`. -/
private theorem colored_read {V W : Type*} [MulAction (FreeGroup ι) V]
    (S : Finset V) (f : ι → Equiv.Perm W) (j : S → W)
    (hf : ∀ (i : ι) (v : S) (h : FreeGroup.of i • v.val ∈ S), f i (j v) = j ⟨_, h⟩)
    (v : S) (l : List (ι × Bool)) (hl : states v.val l ⊆ S) :
    ∃ h : FreeGroup.mk l • v.val ∈ S, FreeGroup.lift f (FreeGroup.mk l) (j v) = j ⟨_, h⟩ := by
  classical
  induction l with
  | nil =>
    rw [← FreeGroup.one_eq_mk, map_one]
    exact ⟨by simp, by simp⟩
  | cons a l ih =>
    rw [states_cons] at hl
    obtain ⟨ha, hi⟩ := ih (fun _ h => hl (Finset.mem_insert_of_mem h))
    have hb : FreeGroup.mk (a :: l) • v.val ∈ S := hl (Finset.mem_insert_self ..)
    refine ⟨hb, ?_⟩
    let u : S := ⟨_, ha⟩
    let w : S := ⟨_, hb⟩
    rcases a with ⟨i, _ | _⟩
    · change FreeGroup.lift f ((FreeGroup.of i)⁻¹ * FreeGroup.mk l) (j v) = j w
      rw [map_mul, map_inv, FreeGroup.lift_apply_of, Equiv.Perm.mul_apply, hi]
      have hw : FreeGroup.of i • w.val = u.val := by
        change FreeGroup.of i • (((FreeGroup.of i)⁻¹ * FreeGroup.mk l) • v.val) = _
        rw [mul_smul, smul_inv_smul]
      apply (f i).symm_apply_eq.mpr
      rw [hf i w (by rw [hw]; exact ha)]
      exact congrArg j (Subtype.ext hw.symm)
    · change FreeGroup.lift f (FreeGroup.of i * FreeGroup.mk l) (j v) = j w
      rw [map_mul, FreeGroup.lift_apply_of, Equiv.Perm.mul_apply, hi]
      have hw : FreeGroup.of i • u.val = w.val := (mul_smul ..).symm
      rw [show f i (j u) = _ from hf i u (by rw [hw]; exact hb)]
      exact congrArg j (Subtype.ext hw)

private theorem colored_walk {V W : Type*} [MulAction (FreeGroup ι) V]
    (S : Finset V) (f : ι → Equiv.Perm W) (j : S → W)
    (hf : ∀ (i : ι) (v : S) (h : FreeGroup.of i • v.val ∈ S), f i (j v) = j ⟨_, h⟩)
    [DecidableEq ι] (v v' : S) (w : FreeGroup ι) (h : w • v.val = v'.val)
    (hl : states v.val w.toWord ⊆ S) : FreeGroup.lift f w (j v) = j v' := by
  obtain ⟨hh, he⟩ := colored_read S f j hf v w.toWord hl
  rw [← FreeGroup.mk_toWord (x := w)]
  exact he.trans (congrArg j (Subtype.ext (by simpa only [FreeGroup.mk_toWord] using h)))

/- An invariant colouring `C` of the pairs of points of two actions extends from finite sets of
points to two finite permutation representations. -/
private theorem complete_coloring {V W : Type*} [MulAction (FreeGroup ι) V]
    [MulAction (FreeGroup ι) W] (S : Finset V) (T : Finset W) (C : V → W → ZMod 2)
    (hc : ∀ g : FreeGroup ι, ∀ v w, C (g • v) (g • w) = C v w) :
    ∃ (f : ι → Equiv.Perm (S × (T → ZMod 2))) (g : ι → Equiv.Perm (T × (S → ZMod 2)))
      (j : S → S × (T → ZMod 2)) (k : T → T × (S → ZMod 2)),
      (∀ (i : ι) (v : S) (h : FreeGroup.of i • v.val ∈ S), f i (j v) = j ⟨_, h⟩) ∧
      (∀ (i : ι) (w : T) (h : FreeGroup.of i • w.val ∈ T), g i (k w) = k ⟨_, h⟩) ∧
      (∀ a p q, edgeColor (FreeGroup.lift f a p) (FreeGroup.lift g a q) = edgeColor p q) ∧
      (∀ v w, edgeColor (j v) (k w) = C v.val w.val) := by
  classical
  obtain ⟨σ, hσ⟩ := complete (X := ι) S
  obtain ⟨τ, hτ⟩ := complete (X := ι) T
  let c (i : ι) (v : S) (w : T) := if FreeGroup.of i • w.val ∈ T then (0 : ZMod 2)
    else C (σ i v).val (τ i w).val - C v.val w.val
  let j (v : S) : S × (T → ZMod 2) := (v, fun w => C v.val w.val)
  let k (w : T) : T × (S → ZMod 2) := (w, 0)
  refine ⟨_, _, j, k, ?_, ?_, preserves_color σ τ c, fun v w => sub_zero _⟩
  · intro i v h
    refine Prod.ext (hσ i v h) (funext fun w => ?_)
    obtain ⟨u, rfl⟩ := (τ i).surjective w
    change C v.val ((τ i).symm (τ i u)).val + c i v ((τ i).symm (τ i u)) =
      C (FreeGroup.of i • v.val) (τ i u).val
    rw [Equiv.symm_apply_apply]
    dsimp only [c]
    rw [hσ i v h]
    split
    · next hu => rw [hτ i u hu]; simp [hc]
    · simp
  · intro i w h
    refine Prod.ext (hτ i w h) (funext fun v => ?_)
    change 0 + c i ((σ i).symm v) w = 0
    simp [c, h]

end Coloring

section Separation

variable {ι : Type u}

private theorem closure_fixes {V W : Type*} [MulAction (FreeGroup ι) V] [DecidableEq ι]
    (S : Finset V) (f : ι → Equiv.Perm W) (j : S → W)
    (hf : ∀ (i : ι) (v : S) (h : FreeGroup.of i • v.val ∈ S), f i (j v) = j ⟨_, h⟩)
    (v : S) (U : Finset (FreeGroup ι)) (h : ∀ w ∈ U, w • v.val = v.val)
    (hl : ∀ w ∈ U, states v.val w.toWord ⊆ S) :
    ∀ w ∈ Subgroup.closure (U : Set (FreeGroup ι)), FreeGroup.lift f w (j v) = j v := by
  intro w hw
  have hle : Subgroup.closure (U : Set (FreeGroup ι)) ≤
      (MulAction.stabilizer (Equiv.Perm W) (j v)).comap (FreeGroup.lift f) := by
    rw [Subgroup.closure_le]
    exact fun u hu => colored_walk S f j hf v v u (h u hu) (hl u hu)
  exact hle hw

/- The separating permutations: colour the pairs of cosets that some element moves to `H` and `K`,
and extend this colouring from finitely many cosets to a finite representation. -/
private theorem exists_perm_lift_ne (H K : Subgroup (FreeGroup ι)) [Group.FG H] [Group.FG K]
    {x : FreeGroup ι} (hx : ∀ a ∈ H, ∀ b ∈ K, a * b ≠ x) :
    ∃ (W : Type u) (_ : Finite W) (g : ι → Equiv.Perm W), ∀ a ∈ H, ∀ b ∈ K,
      FreeGroup.lift g (a * b) ≠ FreeGroup.lift g x := by
  classical
  obtain ⟨U, hU⟩ := Subgroup.isMulFG_iff.mp (show IsMulFG H from inferInstance)
  obtain ⟨V, hV⟩ := Subgroup.isMulFG_iff.mp (show IsMulFG K from inferInstance)
  let P := FreeGroup ι ⧸ H
  let Q := FreeGroup ι ⧸ K
  let p : P := (1 : FreeGroup ι)
  let q : Q := (1 : FreeGroup ι)
  let S := insert p (U.biUnion fun w => states p w.toWord)
  let T := insert q (insert (x • q) ((states q x.toWord) ∪ V.biUnion fun w => states q w.toWord))
  let C (v : P) (w : Q) : ZMod 2 := if ∃ a : FreeGroup ι, a • p = v ∧ a • q = w then 1 else 0
  have hc : ∀ a : FreeGroup ι, ∀ v w, C (a • v) (a • w) = C v w := by
    intro a v w
    have he : (∃ b : FreeGroup ι, b • p = a • v ∧ b • q = a • w) ↔
        ∃ b : FreeGroup ι, b • p = v ∧ b • q = w := by
      constructor
      · rintro ⟨b, hb, hb'⟩
        exact ⟨a⁻¹ * b, by rw [mul_smul, hb, inv_smul_smul], by rw [mul_smul, hb', inv_smul_smul]⟩
      · rintro ⟨b, rfl, rfl⟩
        exact ⟨a * b, mul_smul .., mul_smul ..⟩
    simp only [C, he]
  obtain ⟨f, g, j, k, hf, hg, hc', hC⟩ := complete_coloring S T C hc
  let u : S := ⟨p, by simp [S]⟩
  let v : T := ⟨q, by simp [T]⟩
  let v' : T := ⟨x • q, by simp [T]⟩
  have hcos (J : Subgroup (FreeGroup ι)) (w : FreeGroup ι) :
      w • ((1 : FreeGroup ι) : FreeGroup ι ⧸ J) = ((1 : FreeGroup ι) : FreeGroup ι ⧸ J) ↔
        w ∈ J := by
    change (((w * 1 : FreeGroup ι) : FreeGroup ι ⧸ J) = _) ↔ _
    rw [mul_one, eq_comm, QuotientGroup.eq, inv_one, one_mul]
  have hfu : ∀ a ∈ H, FreeGroup.lift f a (j u) = j u := by
    have hu : ∀ w ∈ U, w • u.val = u.val := fun w hw => (hcos H w).mpr
      (hU ▸ Subgroup.subset_closure hw)
    have hw := closure_fixes S f j hf u U hu (fun a ha z hz =>
      Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨a, ha, hz⟩))
    rwa [hU] at hw
  have hgv : ∀ b ∈ K, FreeGroup.lift g b (k v) = k v := by
    have hv : ∀ w ∈ V, w • v.val = v.val := fun w hw => (hcos K w).mpr
      (hV ▸ Subgroup.subset_closure hw)
    have hw := closure_fixes T g k hg v V hv (fun b hb z hz => Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b, hb, hz⟩))))
    rwa [hV] at hw
  have hv' := colored_walk T g k hg v v' x rfl (fun z hz => Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_union_left _ hz)))
  refine ⟨T × (S → ZMod 2), inferInstance, g, fun a ha b hb he => ?_⟩
  rw [map_mul] at he
  have e : C p (x • q) = C p q := by
    have ht := hc' a (j u) (k v)
    rw [hfu a ha] at ht
    rw [← hC u v', ← hC u v, ← hv', ← he, Equiv.Perm.mul_apply, hgv b hb, ht]
  have hz : C p q = 1 := ite_eq_left ⟨1, one_smul _ _, one_smul _ _⟩
  have hx' : ∃ c : FreeGroup ι, c • p = p ∧ c • q = x • q := by
    by_contra heq
    rw [hz, show C p (x • q) = 0 by simp [C, heq]] at e
    exact absurd e (by decide)
  obtain ⟨c, hc, hc'⟩ := hx'
  refine hx c ((hcos H c).mp hc) (c⁻¹ * x) ((hcos K _).mp ?_) (mul_inv_cancel_left ..)
  change (c⁻¹ * x) • q = q
  rw [mul_smul, ← hc', inv_smul_smul]

end Separation

open scoped Pointwise in
/-- **Products of two finitely generated subgroups of a free group are separable.** Let $H$ and $K$
be finitely generated subgroups of a free group $F$, on any set of generators, and let $x \in F$ be
an element that is not of the form $ab$ with $a \in H$ and $b \in K$. Then there is a homomorphism
$q$ from $F$ to a finite group such that $q(x)$ is not of the form $q(a)q(b)$ with $a \in H$ and
$b \in K$.

Source: G. A. Niblo, Separability Properties of Free Groups and Surface Groups, J. of Pure and
Applied Algebra 78 (1992); R. Gitik and E. Rips, On double cosets in free groups,
arXiv:1306.0033v1 (2013), p. 1; formalized here. -/
public theorem FreeGroup.exists_finite_monoidHom_notMem_image_mul {ι : Type u}
    (H K : Subgroup (FreeGroup ι)) [Group.FG H] [Group.FG K] {x : FreeGroup ι}
    (hx : x ∉ (H : Set (FreeGroup ι)) * (K : Set (FreeGroup ι))) :
    ∃ (Q : Type u) (_ : Group Q) (_ : Finite Q) (q : FreeGroup ι →* Q),
      q x ∉ q '' ((H : Set (FreeGroup ι)) * (K : Set (FreeGroup ι))) := by
  obtain ⟨W, _, g, hg⟩ := exists_perm_lift_ne H K fun a ha b hb h => hx ⟨a, ha, b, hb, h⟩
  refine ⟨Equiv.Perm W, inferInstance, inferInstance, FreeGroup.lift g, ?_⟩
  rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, h⟩
  exact hg a ha b hb h
