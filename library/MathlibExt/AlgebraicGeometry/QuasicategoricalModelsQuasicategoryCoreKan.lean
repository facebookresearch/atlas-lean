/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.QuasicategoricalModels
public import MathlibExt.AlgebraicTopology.NativeQuasicategoryFunctors
import Mathlib.AlgebraicTopology.Quasicategory.CompStruct
import Mathlib.AlgebraicTopology.SimplicialSet.Op

/-!
# The core of a quasicategory

`quasicategory_core_kan` proves that the subcomplex of equivalence edges is Kan.
-/

@[expose] public section

namespace WantedExt.AlgebraicGeometry.QuasicategoricalModelsWanted

open CategoryTheory
open MathlibExt.AlgebraicTopology.QuasicategoricalModels

universe u v w

section Helpers

open SSet Opposite
open scoped Simplicial

variable {X : SSet.{u}} {n : ℕ}

-- Natural indices make it possible to shift an entire family of faces at once.
private def d (X : SSet) {n : ℕ} (i : ℕ) (x : X _⦋n + 1⦌) : X _⦋n⦌ :=
  X.δ (if h : i < n + 2 then ⟨i, h⟩ else 0) x

private lemma df (i : Fin (n + 2)) (x : X _⦋n + 1⦌) :
    d X i.val x = X.δ i x := by simp [d, i.isLt]

private lemma dd (x : X _⦋n + 2⦌) {i j : ℕ} (h : i ≤ j) (hj : j ≤ n + 1) :
    d X i (d X (j + 1) x) = d X j (d X i x) := by
  simp only [d, dite_eq_left (show i < n + 2 by omega), dite_eq_left (show i < n + 3 by omega),
    dite_eq_left (show j < n + 2 by omega), dite_eq_left (show j + 1 < n + 3 by omega)]
  exact X.δ_comp_δ_apply (i := ⟨i, by omega⟩) (j := ⟨j, by omega⟩) h x

private def Compatible (X : SSet) {n : ℕ} (k : ℕ) (f : ℕ → X _⦋n + 1⦌) :=
  ∀ i j : ℕ, i ≤ j → j ≤ n + 1 → i ≠ k → j + 1 ≠ k →
    d X i (f (j + 1)) = d X j (f i)

private def Fill (X : SSet) (n k : ℕ) :=
  ∀ f : ℕ → X _⦋n + 1⦌, Compatible X k f →
    ∃ x : X _⦋n + 2⦌, ∀ i : ℕ, i ≤ n + 2 → i ≠ k → d X i x = f i

private def Inner (X : SSet) := ∀ n k, 0 < k → k < n + 2 → Fill X n k

private lemma inner [Quasicategory X] : Inner X := by
  intro n k hk hkn f hf
  let l : Fin (n + 3) := ⟨k, by omega⟩
  let g := fun (i : Fin (n + 3)) (_ : i ≠ l) => yonedaEquiv.symm (f i.val)
  have hg : horn.IsCompatible g := by
    rw [horn.isCompatible_iff]
    intro i j hi hj hij
    obtain ⟨i, rfl⟩ := i.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hij)
    obtain ⟨j, rfl⟩ := j.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hij)
    simp only [g, Fin.pred_succ, Fin.castPred_castSucc, stdSimplex.δ_comp_yonedaEquiv_symm]
    congr 1
    change i.val < j.val + 1 at hij
    have e := hf i.val j.val (by omega) (by omega)
      (fun h => hi (Fin.ext h)) (fun h => hj (Fin.ext h))
    rw [df, df] at e
    exact e.symm
  obtain ⟨a, ha⟩ := hg.exists_desc
  obtain ⟨b, rfl⟩ := Quasicategory.hornFilling (i := l) hk hkn a
  refine ⟨yonedaEquiv b, fun i hi h => ?_⟩
  let j : Fin (n + 3) := ⟨i, by omega⟩
  have e := ha j (fun he => h (congrArg Fin.val he))
  rw [← Category.assoc, horn.ι_ι] at e
  change d X j.val _ = _
  rw [df, ← stdSimplex.yonedaEquiv_δ_comp, e]
  exact Equiv.apply_symm_apply _ _

-- The two middle faces of this tetrahedron are degenerate. This extra
-- coherence allows the same construction to be iterated over a simplex.
private lemma tetra (h : Inner X) (f : X _⦋1⦌) (hf : IsEquivalenceEdge X f) :
    ∃ z : X _⦋3⦌, d X 1 z = X.σ 0 f ∧ d X 2 z = X.σ 1 f := by
  obtain ⟨g, a, b, a2, a0, a1, b2, b0, b1⟩ := hf
  obtain ⟨c, hc⟩ := h 1 2 (by decide) (by decide)
    (fun i => if i = 0 then b else if i = 1 then X.σ 0 f else a) (by
      intro i j hij hj hi hk
      obtain (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) :
          i = 0 ∧ j = 0 ∨ i = 0 ∧ j = 2 ∨ i = 1 ∧ j = 2 := by omega
      · exact (X.δ_comp_σ_self_apply 0 f).trans b0.symm
      · exact a0.trans b2.symm
      · exact a1.trans (X.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) f).symm)
  have c0 : X.δ 0 c = b := hc 0 (by decide) (by decide)
  have c1 : X.δ 1 c = X.σ 0 f := hc 1 (by decide) (by decide)
  have c3 : X.δ 3 c = a := hc 3 (by decide) (by decide)
  let t := X.δ 2 c
  have t0 : X.δ 0 t = X.σ 0 (X.δ 0 f) :=
    (dd c (i := 0) (j := 1) (by decide) (by decide)).trans
      (show X.δ 1 (X.δ 0 c) = _ by rw [c0, b1])
  have t1 : X.δ 1 t = f :=
    (dd c (i := 1) (j := 1) (by decide) (by decide)).trans
      (show X.δ 1 (X.δ 1 c) = _ by rw [c1]; exact X.δ_comp_σ_succ_apply 0 f)
  have t2 : X.δ 2 t = f :=
    (dd c (i := 2) (j := 2) (by decide) (by decide)).symm.trans
      (show X.δ 2 (X.δ 3 c) = _ by rw [c3, a2])
  have g1 : X.δ 1 g = X.δ 0 f := by
    rw [← b2]
    exact (dd b (i := 1) (j := 1) (by decide) (by decide)).trans
      (show X.δ 1 (X.δ 1 b) = _ by rw [b1]; exact X.δ_comp_σ_succ_apply 0 _)
  obtain ⟨r, hr⟩ := h 1 1 (by decide) (by decide)
    (fun i => if i = 0 then X.σ 0 g else if i = 2 then a else t) (by
      intro i j hij hj hi hk
      obtain (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) :
          i = 0 ∧ j = 1 ∨ i = 0 ∧ j = 2 ∨ i = 2 ∧ j = 2 := by omega
      · exact a0.trans (X.δ_comp_σ_succ_apply 0 g).symm
      · rw [← g1] at t0
        exact t0.trans (X.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) g).symm
      · exact t2.trans a2.symm)
  have r0 : X.δ 0 r = X.σ 0 g := hr 0 (by decide) (by decide)
  have r2 : X.δ 2 r = a := hr 2 (by decide) (by decide)
  have r3 : X.δ 3 r = t := hr 3 (by decide) (by decide)
  obtain ⟨z, hz⟩ := h 2 1 (by decide) (by decide)
    (fun i => if i = 0 then X.σ 0 b else if i = 2 then c else if i = 3 then X.σ 2 t else r)
    (by
      intro i j hij hj hi hk
      obtain (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) :
          i = 0 ∧ j = 1 ∨ i = 0 ∧ j = 2 ∨ i = 0 ∧ j = 3 ∨
          i = 2 ∧ j = 2 ∨ i = 2 ∧ j = 3 ∨ i = 3 ∧ j = 3 := by omega
      · exact c0.trans (X.δ_comp_σ_succ_apply 0 b).symm
      · have e : X.σ 1 (X.δ 0 t) = X.σ 0 (X.δ 1 b) := by
          rw [t0, b1]
          exact (X.σ_comp_σ_apply (i := 0) (j := 0) (by decide) _).symm
        exact (X.δ_comp_σ_of_le_apply (i := 0) (j := 1) (by decide) t).trans
          (e.trans (X.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) b).symm)
      · rw [← b2] at r0
        exact r0.trans (X.δ_comp_σ_of_gt_apply (i := 2) (j := 0) (by decide) b).symm
      · exact X.δ_comp_σ_self_apply 2 t
      · exact r2.trans c3.symm
      · exact r3.trans (X.δ_comp_σ_succ_apply 2 t).symm)
  have z2 : X.δ 2 z = c := hz 2 (by decide) (by decide)
  have z3 : X.δ 3 z = X.σ 2 t := hz 3 (by decide) (by decide)
  refine ⟨X.δ 1 z, (dd z (i := 1) (j := 1) (by decide) (by decide)).symm.trans ?_,
    (dd z (i := 1) (j := 2) (by decide) (by decide)).symm.trans ?_⟩
  · change X.δ 1 (X.δ 2 z) = _
    rw [z2, c1]
  · change X.δ 1 (X.δ 3 z) = _
    rw [z3]
    exact (X.δ_comp_σ_of_le_apply (i := 1) (j := 1) (by decide) t).trans
      (congrArg (X.σ 1) t1)

private lemma ds0 (x : X _⦋n + 1⦌) {i : ℕ} (hi : 1 ≤ i) (hn : i ≤ n + 1) :
    d X (i + 1) (X.σ 0 x) = X.σ 0 (d X i x) := by
  simp only [d, dite_eq_left (show i < n + 2 by omega),
    dite_eq_left (show i + 1 < n + 3 by omega)]
  exact X.δ_comp_σ_of_gt_apply (i := ⟨i, by omega⟩) (j := 0)
    (show 0 < i from hi) x

private lemma ds1 (x : X _⦋n + 2⦌) {i : ℕ} (hi : 2 ≤ i) (hn : i ≤ n + 2) :
    d X (i + 1) (X.σ 1 x) = X.σ 1 (d X i x) := by
  simp only [d, dite_eq_left (show i < n + 3 by omega),
    dite_eq_left (show i + 1 < n + 4 by omega)]
  exact X.δ_comp_σ_of_gt_apply (i := ⟨i, by omega⟩) (j := 1)
    (by simp [Fin.lt_def]; omega) x

private lemma ds00 (x : X _⦋n⦌) : d X 0 (X.σ 0 x) = x :=
  X.δ_comp_σ_self_apply 0 x

private lemma ds10 (x : X _⦋n⦌) : d X 1 (X.σ 0 x) = x :=
  X.δ_comp_σ_succ_apply 0 x

private lemma ds01 (x : X _⦋n + 1⦌) :
    d X 0 (X.σ 1 x) = X.σ 0 (d X 0 x) :=
  X.δ_comp_σ_of_le_apply (i := 0) (j := 0) (by simp) x

private lemma ds11 (x : X _⦋n + 1⦌) : d X 1 (X.σ 1 x) = x :=
  X.δ_comp_σ_self_apply 1 x

-- Extend the tetrahedron from the faces omitting a vertex after the first edge.
private lemma extend (h : Inner X) (x : X _⦋n + 2⦌) (z : ℕ → X _⦋n + 3⦌)
    (p : ∀ i, 2 ≤ i → i ≤ n + 2 →
      d X 1 (z i) = X.σ 0 (d X i x) ∧ d X 2 (z i) = X.σ 1 (d X i x))
    (q : ∀ i j, 2 ≤ i → i ≤ j → j ≤ n + 1 →
      d X (i + 2) (z (j + 1)) = d X (j + 2) (z i)) :
    ∃ y : X _⦋n + 4⦌, (d X 1 y = X.σ 0 x ∧ d X 2 y = X.σ 1 x) ∧
      ∀ i, 2 ≤ i → i ≤ n + 2 → d X (i + 2) y = z i := by
  let b := fun i : ℕ => if i = 0 then x else if i = 1 then X.σ 0 (d X 0 x)
    else d X 0 (z (i - 1))
  have bt (i : ℕ) (hi : 2 ≤ i) : b (i + 1) = d X 0 (z i) := by
    simp [b, show i ≠ 0 by omega]
  obtain ⟨a, ha⟩ := h (n + 1) 2 (by omega) (by omega) b (by
    intro i j hij hj hi hk
    by_cases hj' : j = 0
    · subst j
      obtain rfl : i = 0 := by omega
      exact ds00 _
    rw [bt j (by omega)]
    obtain rfl | rfl | hi' : i = 0 ∨ i = 1 ∨ 3 ≤ i := by omega
    · rw [← dd (z j) (i := 0) (j := 0) (by omega) (by omega),
        (p j (by omega) hj).1, ds00]
      rfl
    · rw [← dd (z j) (i := 0) (j := 1) (by omega) (by omega),
        (p j (by omega) hj).2, ds01]
      obtain _ | j := j
      · omega
      change _ = d X (j + 1) (X.σ 0 (d X 0 x))
      rw [ds0 _ (by omega) (by omega), dd x (by omega) (by omega)]
    · obtain _ | i := i
      · omega
      obtain _ | j := j
      · omega
      rw [bt i (by omega), ← dd (z (j + 1)) (i := 0) (j := i + 1) (by omega) (by omega),
        q i j (by omega) (by omega) (by omega), dd _ (by omega) (by omega)])
  let c := fun i : ℕ => if i = 0 then a else if i = 1 then X.σ 0 x
    else if i = 2 then X.σ 1 x else z (i - 2)
  have ct (i : ℕ) (hi : 2 ≤ i) : c (i + 2) = z i := by
    simp [c, show i ≠ 0 by omega]
  obtain ⟨y, hy⟩ := h (n + 2) 3 (by omega) (by omega) c (by
    intro i j hij hj hi hk
    obtain rfl | rfl | hj' : j = 0 ∨ j = 1 ∨ 3 ≤ j := by omega
    · obtain rfl : i = 0 := by omega
      exact (ds00 x).trans (ha 0 (by omega) (by omega)).symm
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact (ds01 x).trans (ha 1 (by omega) (by omega)).symm
      · exact (ds11 x).trans (ds10 x).symm
    obtain _ | j := j
    · omega
    rw [ct j (by omega)]
    obtain rfl | rfl | rfl | hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ 4 ≤ i := by omega
    · exact ((ha (j + 1) hj (by omega)).trans (bt j (by omega))).symm
    · exact (p j (by omega) (by omega)).1.trans (ds0 x (by omega) (by omega)).symm
    · exact (p j (by omega) (by omega)).2.trans (ds1 x (by omega) (by omega)).symm
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
      obtain _ | j := j
      · omega
      rw [ct k (by omega)]
      exact q k j (by omega) (by omega) (by omega))
  exact ⟨y, ⟨hy 1 (by omega) (by omega), hy 2 (by omega) (by omega)⟩,
    fun i hi hn => (hy (i + 2) (by omega) (by omega)).trans (ct i hi)⟩

-- Make the choices simultaneously in each dimension so that two coinciding
-- faces receive the same extension.
private lemma coherent (h : Inner X) (e : ∀ x, IsEquivalenceEdge X x) (n : ℕ) :
    ∃ C : X _⦋n + 1⦌ → X _⦋n + 3⦌,
      (∀ x, d X 1 (C x) = X.σ 0 x ∧ d X 2 (C x) = X.σ 1 x) ∧
      ∀ x y i j, 2 ≤ i → i ≤ n + 1 → 2 ≤ j → j ≤ n + 1 →
        d X i x = d X j y → d X (i + 2) (C x) = d X (j + 2) (C y) := by
  induction n with
  | zero =>
    choose C hC using fun x => tetra h x (e x)
    exact ⟨C, hC, by intros; omega⟩
  | succ n ih =>
    obtain ⟨C, p, q⟩ := ih
    choose D hD using fun x : X _⦋n + 2⦌ =>
      extend h x (fun i => C (d X i x)) (fun _ _ _ => p _)
        (fun i j hi hij hj => q _ _ i j hi (by omega) (by omega) hj (dd x hij hj))
    refine ⟨D, fun x => (hD x).1, ?_⟩
    intro x y i j hi hin hj hjn he
    rw [(hD x).2 i hi hin, (hD y).2 j hj hjn, he]

private lemma leftFill (h : Inner X) (e : ∀ x, IsEquivalenceEdge X x) (n : ℕ) :
    Fill X n 0 := by
  intro f hf
  obtain ⟨C, p, q⟩ := coherent h e n
  let z := fun i => d X 3 (C (f i))
  have z1 (i : ℕ) : d X 1 (z i) = X.σ 0 (d X 1 (f i)) := by
    unfold z
    rw [dd _ (by omega) (by omega), (p _).1, ds0 _ (by omega) (by omega)]
  have z2 (i : ℕ) : d X 2 (z i) = f i := by
    unfold z
    rw [dd _ (by omega) (by omega), (p _).2]
    exact X.δ_comp_σ_succ_apply 1 _
  have zt (i j : ℕ) (hi : 2 ≤ i) (hij : i ≤ j) (hj : j ≤ n + 1) :
      d X (i + 1) (z (j + 1)) = d X (j + 1) (z i) := by
    unfold z
    rw [← dd _ (i := 3) (j := i + 1) (by omega) (by omega),
      q _ _ i j hi (by omega) (by omega) hj (hf i j hij hj (by omega) (by omega)),
      dd _ (by omega) (by omega)]
  let b := fun i => if i = 0 then f 1 else d X 0 (z i)
  obtain ⟨a, ha⟩ := h n 1 (by omega) (by omega) b (by
    intro i j hij hj hi hk
    simp only [b, Nat.succ_ne_zero, ite_false]
    by_cases hi' : i = 0
    · subst i
      rw [← dd _ (i := 0) (j := 0) (by omega) (by omega), z1, ds00,
        hf 1 j (by omega) hj (by omega) (by omega), ite_eq_left rfl]
    rw [ite_eq_right hi', ← dd _ (i := 0) (j := i) (by omega) (by omega),
      zt i j (by omega) hij hj, dd _ (by omega) (by omega)])
  let c := fun i : ℕ => if i = 0 then a else if i = 1 then X.σ 0 (f 1) else z (i - 1)
  have ct (i : ℕ) (hi : 2 ≤ i) : c (i + 1) = z i := by
    simp [c, show i ≠ 0 by omega]
  obtain ⟨y, hy⟩ := h (n + 1) 2 (by omega) (by omega) c (by
    intro i j hij hj hi hk
    by_cases hj' : j = 0
    · subst j
      obtain rfl : i = 0 := by omega
      exact (ds00 _).trans (ha 0 (by omega) (by omega)).symm
    rw [ct j (by omega)]
    obtain rfl | rfl | hi' : i = 0 ∨ i = 1 ∨ 3 ≤ i := by omega
    · have eq := ha j hj (by omega)
      rw [show b j = d X 0 (z j) from ite_eq_right hj'] at eq
      exact eq.symm
    · obtain _ | j := j
      · omega
      change _ = d X (j + 1) (X.σ 0 (f 1))
      rw [z1, hf 1 j (by omega) (by omega) (by omega) (by omega), ds0 _ (by omega) (by omega)]
    · obtain _ | i := i
      · omega
      obtain _ | j := j
      · omega
      rw [ct i (by omega)]
      exact zt i j (by omega) (by omega) (by omega))
  refine ⟨d X 2 y, fun i hi hk => ?_⟩
  by_cases hi' : i = 1
  · subst i
    rw [dd y (by omega) (by omega), hy 1 (by omega) (by omega)]
    exact ds10 _
  rw [← dd y (i := 2) (j := i) (by omega) (by omega), hy _ (by omega) (by omega),
    ct i (by omega), z2]

private lemma opFace (i : ℕ) (hi : i ≤ n + 1) (x : X.op _⦋n + 1⦌) :
    opObjEquiv (d X.op i x) = d X (n + 1 - i) (opObjEquiv x) := by
  simp only [d, dite_eq_left (show i < n + 2 by omega),
    dite_eq_left (show n + 1 - i < n + 2 by omega), op_δ, Equiv.apply_symm_apply]
  have eq : (⟨i, by omega⟩ : Fin (n + 2)).rev = ⟨n + 1 - i, by omega⟩ := by
    ext
    simp [Fin.rev]
  rw [eq]

private lemma opInv (e : ∀ x, IsEquivalenceEdge X x) (x : X.op _⦋1⦌) :
    IsEquivalenceEdge X.op x := by
  obtain ⟨g, a, b, a2, a0, a1, b2, b0, b1⟩ := e (opObjEquiv x)
  refine ⟨opObjEquiv.symm g, opObjEquiv.symm b, opObjEquiv.symm a, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply opObjEquiv.injective
    simp only [op_δ, op_σ, Equiv.apply_symm_apply]
  exacts [b0, b2, b1, a0, a2, a1]

private lemma opInner (h : Inner X) : Inner X.op := by
  intro n k hk hkn f hf
  obtain ⟨x, hx⟩ := h n (n + 2 - k) (by omega) (by omega)
    (fun i => opObjEquiv (f (n + 2 - i))) (by
      intro i j hij hj hi hk'
      have eq := congrArg opObjEquiv
        (hf (n + 1 - j) (n + 1 - i) (by omega) (by omega) (by omega) (by omega))
      rw [opFace _ (by omega), opFace _ (by omega),
        show n + 1 - (n + 1 - j) = j by omega, show n + 1 - (n + 1 - i) = i by omega,
        show n + 1 - i + 1 = n + 2 - i by omega,
        show n + 1 - j = n + 2 - (j + 1) by omega] at eq
      exact eq.symm)
  refine ⟨opObjEquiv.symm x, fun i hi hik => opObjEquiv.injective ?_⟩
  rw [opFace _ hi, Equiv.apply_symm_apply, hx _ (by omega) (by omega),
    show n + 2 - (n + 2 - i) = i by omega]

private lemma allFill (h : Inner X) (e : ∀ x, IsEquivalenceEdge X x)
    (n k : ℕ) (hk : k ≤ n + 2) : Fill X n k := by
  obtain rfl | hk' | rfl : k = 0 ∨ 0 < k ∧ k < n + 2 ∨ k = n + 2 := by omega
  · exact leftFill h e n
  · exact h n k hk'.1 hk'.2
  intro f hf
  obtain ⟨x, hx⟩ := leftFill (opInner h) (opInv e) n
    (fun i => opObjEquiv.symm (f (n + 2 - i))) (by
      intro i j hij hj hi hk'
      apply opObjEquiv.injective
      rw [opFace _ (by omega), opFace _ (by omega), Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, show n + 2 - i = n + 1 - i + 1 by omega,
        show n + 2 - (j + 1) = n + 1 - j by omega]
      exact (hf _ _ (by omega) (by omega) (by omega) (by omega)).symm)
  refine ⟨opObjEquiv x, fun i hi hik => ?_⟩
  have eq := congrArg opObjEquiv (hx (n + 2 - i) (by omega) (by omega))
  rw [opFace _ (by omega), Equiv.apply_symm_apply,
    show n + 2 - (n + 2 - i) = i by omega] at eq
  exact eq

private lemma kan (h : Inner X) (e : ∀ x, IsEquivalenceEdge X x) : KanComplex X := by
  rw [KanComplex.iff]
  intro n k f hf
  cases n with
  | zero =>
    fin_cases k
    · refine ⟨yonedaEquiv.symm (X.σ 0 (yonedaEquiv (f 1 (by decide)))), ?_⟩
      intro i hi
      fin_cases i
      · contradiction
      rw [stdSimplex.δ_comp_yonedaEquiv_symm]
      exact (congrArg yonedaEquiv.symm (ds10 _)).trans (Equiv.symm_apply_apply _ _)
    · refine ⟨yonedaEquiv.symm (X.σ 0 (yonedaEquiv (f 0 (by decide)))), ?_⟩
      intro i hi
      fin_cases i
      · rw [stdSimplex.δ_comp_yonedaEquiv_symm]
        exact (congrArg yonedaEquiv.symm (ds00 _)).trans (Equiv.symm_apply_apply _ _)
      · contradiction
  | succ n =>
    obtain ⟨l, hl⟩ : ∃ l, l ≠ k := exists_ne k
    let g := fun i : ℕ => if hi : i < n + 3 ∧ i ≠ k.val then
        yonedaEquiv (f ⟨i, hi.1⟩ (fun eq => hi.2 (congrArg Fin.val eq)))
      else yonedaEquiv (f l hl)
    have ge (i : Fin (n + 3)) (hi : i ≠ k) : g i.val = yonedaEquiv (f i hi) := by
      simp [g, i.isLt, show i.val ≠ k.val from fun eq => hi (Fin.ext eq)]
    obtain ⟨x, hx⟩ := allFill h e n k.val (by omega) g (by
      intro i j hij hj hi hk
      let a : Fin (n + 2) := ⟨i, by omega⟩
      let b : Fin (n + 2) := ⟨j, by omega⟩
      have ha : a.castSucc ≠ k := fun eq => hi (congrArg Fin.val eq)
      have hb : b.succ ≠ k := fun eq => hk (congrArg Fin.val eq)
      have eq := congrArg yonedaEquiv (hf.δ_pred_comp a.castSucc b.succ ha hb
        (Fin.castSucc_lt_succ_iff.mpr hij))
      rw [Fin.pred_succ, Fin.castPred_castSucc, stdSimplex.yonedaEquiv_δ_comp,
        stdSimplex.yonedaEquiv_δ_comp] at eq
      change d X a.val (g b.succ.val) = d X b.val (g a.castSucc.val)
      rw [ge _ ha, ge _ hb, df, df]
      exact eq.symm)
    refine ⟨yonedaEquiv.symm x, fun i hi => ?_⟩
    have eq := hx i.val (by omega) (fun eq => hi (Fin.ext eq))
    rw [df, ge i hi] at eq
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, eq, Equiv.symm_apply_apply]

private lemma invData {x y : X _⦋0⦌} (f : Edge x y) :
    IsEquivalenceEdge X f.edge ↔ Nonempty (Edge.InvStruct f) := by
  constructor
  · rintro ⟨g, a, b, a2, a0, a1, b2, b0, b1⟩
    have gs : X.δ 1 g = y := by
      rw [← a0, ← f.tgt_eq, ← a2]
      exact (dd a (i := 0) (j := 1) (by decide) (by decide)).symm
    have gt : X.δ 0 g = x := by
      rw [← b2, ← f.src_eq, ← b0]
      exact dd b (i := 0) (j := 1) (by decide) (by decide)
    rw [f.src_eq] at a1
    rw [f.tgt_eq] at b1
    exact ⟨⟨Edge.mk g gs gt, .mk a a2 a0 a1, .mk b b2 b0 b1⟩⟩
  · rintro ⟨i⟩
    refine ⟨i.inv.edge, i.homInvId.simplex, i.invHomId.simplex,
      i.homInvId.d₂, i.homInvId.d₀, ?_, i.invHomId.d₂, i.invHomId.d₀, ?_⟩
    · rw [f.src_eq]
      exact i.homInvId.d₁
    · rw [f.tgt_eq]
      exact i.invHomId.d₁

private lemma compEdge [Quasicategory X] (s : X _⦋2⦌)
    (h₂ : IsEquivalenceEdge X (X.δ 2 s)) (h₀ : IsEquivalenceEdge X (X.δ 0 s)) :
    IsEquivalenceEdge X (X.δ 1 s) := by
  obtain ⟨x, y, z, f, g, k, t, rfl⟩ := Edge.CompStruct.exists_of_simplex s
  rw [t.d₂, invData] at h₂
  rw [t.d₀, invData] at h₀
  rw [t.d₁, invData]
  obtain ⟨a⟩ := h₂
  obtain ⟨b⟩ := h₀
  let c := b.inv.compStruct a.inv
  exact ⟨⟨_, Edge.assoc t (Edge.assoc' b.homInvId c (.idComp _)) a.homInvId,
    Edge.assoc c (Edge.assoc' a.invHomId t (.idComp _)) b.invHomId⟩⟩

private lemma coreEdge (f : (core X) _⦋1⦌) : IsEquivalenceEdge X f.val := by
  have eq : edgeInclusion (n := ⦋1⦌) 0 1 (by decide) = 𝟙 _ := by
    ext i
    fin_cases i <;> rfl
  have h := f.property 0 1 (by decide)
  rw [eq, op_id, X.map_id] at h
  exact h

private lemma memEdge (f : X _⦋1⦌) (hf : IsEquivalenceEdge X f) :
    f ∈ (coreSubcomplex X).obj _ := by
  change ∀ i j : Fin 2, ∀ h : i ≤ j,
    IsEquivalenceEdge X (X.map (edgeInclusion (n := ⦋1⦌) i j h).op f)
  intro i j hij
  by_cases h : i = j
  · subst j
    let v := SimplexCategory.const ⦋0⦌ ⦋1⦌ i
    have eq : edgeInclusion i i hij = SimplexCategory.σ 0 ≫ v := by
      ext k
      fin_cases k <;> rfl
    rw [eq, op_comp, X.map_comp, ConcreteCategory.comp_apply]
    exact (invData (Edge.id (X.map v.op f))).2 ⟨.invStructId _⟩
  · have eq : edgeInclusion i j hij = 𝟙 _ := by
      obtain rfl : i = 0 := by omega
      obtain rfl : j = 1 := by omega
      ext k
      fin_cases k <;> rfl
    rw [eq, op_id, X.map_id]
    exact hf

private lemma viaFace (s : X _⦋n + 1⦌) (i j : Fin (n + 2)) (h : i ≤ j)
    (k : Fin (n + 2)) (hi : i ≠ k) (hj : j ≠ k)
    (hs : X.δ k s ∈ (coreSubcomplex X).obj _) :
    IsEquivalenceEdge X (X.map (edgeInclusion (n := ⦋n + 1⦌) i j h).op s) := by
  obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hi
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hj
  have hij : i ≤ j := (Fin.succAboveOrderEmb k).le_iff_le.mp h
  have eq := edgeInclusion_comp (SimplexCategory.δ k) i j hij
  change _ = edgeInclusion (n := ⦋n + 1⦌) _ _ h at eq
  rw [← eq, op_comp, X.map_comp, ConcreteCategory.comp_apply]
  exact hs i j hij

private lemma memTriangle [Quasicategory X] (s : X _⦋2⦌)
    (h₂ : IsEquivalenceEdge X (X.δ 2 s)) (h₀ : IsEquivalenceEdge X (X.δ 0 s)) :
    s ∈ (coreSubcomplex X).obj _ := by
  change ∀ i j : Fin 3, ∀ h : i ≤ j,
    IsEquivalenceEdge X (X.map (edgeInclusion (n := ⦋2⦌) i j h).op s)
  intro i j hij
  by_cases h : i ≠ 0 ∧ j ≠ 0
  · exact viaFace s i j hij 0 h.1 h.2 (memEdge _ h₀)
  by_cases h' : i ≠ 2 ∧ j ≠ 2
  · exact viaFace s i j hij 2 h'.1 h'.2 (memEdge _ h₂)
  have h1 : i ≠ 1 ∧ j ≠ 1 := by
    revert h h' hij
    revert i j
    decide
  exact viaFace s i j hij 1 h1.1 h1.2 (memEdge _ (compEdge s h₂ h₀))

private lemma coreInv [Quasicategory X] (f : (core X) _⦋1⦌) :
    IsEquivalenceEdge (core X) f := by
  let e := Edge.mk f.val rfl rfl
  obtain ⟨i⟩ := (invData e).mp (coreEdge f)
  have hg := (invData i.inv).mpr ⟨i.invStructInv⟩
  have ha := memTriangle i.homInvId.simplex
    (i.homInvId.d₂.symm ▸ coreEdge f) (i.homInvId.d₀.symm ▸ hg)
  have hb := memTriangle i.invHomId.simplex
    (i.invHomId.d₂.symm ▸ hg) (i.invHomId.d₀.symm ▸ coreEdge f)
  exact ⟨⟨_, memEdge _ hg⟩, ⟨_, ha⟩, ⟨_, hb⟩, Subtype.ext i.homInvId.d₂,
    Subtype.ext i.homInvId.d₀, Subtype.ext i.homInvId.d₁, Subtype.ext i.invHomId.d₂,
    Subtype.ext i.invHomId.d₀, Subtype.ext i.invHomId.d₁⟩

private lemma coreInner [Quasicategory X] : Inner (core X) := by
  intro n k hk hkn f hf
  obtain ⟨s, hs⟩ := inner (X := X) n k hk hkn (fun i => (f i).val) (by
    intro i j hij hj hi hjk
    exact congrArg Subtype.val (hf i j hij hj hi hjk))
  have mem : s ∈ (coreSubcomplex X).obj _ := by
    cases n with
    | zero =>
      apply memTriangle
      · change IsEquivalenceEdge X (d X 2 s)
        exact (hs 2 (by omega) (by omega)).symm ▸ coreEdge (f 2)
      · change IsEquivalenceEdge X (d X 0 s)
        exact (hs 0 (by omega) (by omega)).symm ▸ coreEdge (f 0)
    | succ n =>
      intro i j hij
      change Fin (n + 4) at i j
      obtain ⟨l, hl, li, lj, lk⟩ :
          ∃ l : ℕ, l < n + 4 ∧ i.val ≠ l ∧ j.val ≠ l ∧ l ≠ k := by
        by_cases h : i.val ≠ 0 ∧ j.val ≠ 0
        · exact ⟨0, by omega⟩
        by_cases h' : i.val ≠ n + 3 ∧ j.val ≠ n + 3
        · exact ⟨n + 3, by omega⟩
        by_cases h'' : k = 1
        · exact ⟨2, by omega⟩
        exact ⟨1, by omega⟩
      let m : Fin (n + 4) := ⟨l, hl⟩
      refine viaFace s i j hij m (fun eq => li (congrArg Fin.val eq))
        (fun eq => lj (congrArg Fin.val eq)) ?_
      rw [← df m, hs _ (by omega) lk]
      exact (f l).property
  exact ⟨⟨s, mem⟩, fun i hi hik => Subtype.ext (hs i hi hik)⟩

end Helpers

/-- The actual equivalence-edge core of a quasicategory is a Kan complex.

Source: [J. Lurie, *Higher Topos Theory* (§1.2.5, Proposition 1.2.5.3, pp. 35–36)][lurie2017htt],
identifying the largest simplicial subset whose edges are equivalences and stating that it is a
Kan complex (the universal property in that proposition is not stated here). -/
public theorem quasicategory_core_kan (X : SSet) [SSet.Quasicategory X] :
  SSet.KanComplex (core X) := by
  exact kan coreInner coreInv

end WantedExt.AlgebraicGeometry.QuasicategoricalModelsWanted
