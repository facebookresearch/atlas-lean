/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.TensorAlgebra.Grading
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Algebra.Module.Equiv.Opposite

/-!
# Recognizing the tensor algebra by multiplication on the right

The scalar part and the last generator separate tensors. Iterating this separation a finite
number of times recovers each tensor, with no basis choice for the space of generators.
Positive degrees are needed to show that all elements of the target are reached.

## References

* A. Hatcher, *Algebraic Topology*, author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §4.J,
  Lemma 4J.2, pp. 472–473. Page numbers here are those of that edition.
-/

public noncomputable section
open Function TensorProduct DirectSum
open scoped TensorProduct
namespace TensorAlgebra.Recognition
variable {R A V : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  [AddCommMonoid V] [Module R V] (i : V →ₗ[R] A)

/-- **Multiplication by a final generator.** A linear map from a module $V$ to an algebra
$A$ defines a linear map $A\otimes_R V\to A$ by sending $a\otimes v$ to $a\,i(v)$.
No commutativity of multiplication in $A$ is assumed.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Lemma 4J.2, p. 472, over a field. Here the construction is given
over any commutative semiring. -/
def last : A ⊗[R] V →ₗ[R] A := (LinearMap.mul' R A).comp (TensorProduct.map LinearMap.id i)

@[simp] theorem last_tmul (a : A) (v : V) : last i (a ⊗ₜ[R] v) = a * i v := by
  simp [last, LinearMap.mul'_apply]

/-- **The scalar and last-generator map.**
Let $R$ be a commutative semiring, $A$ an associative unital $R$-algebra, $V$ an $R$-module,
and $i:V\to A$ an $R$-linear map. Define $d:R\times(A\otimes_R V)\to A$ by
$d(r,z)=r\,1_A+\mu_i(z)$, where $\mu_i(a\otimes v)=a\,i(v)$.
Bijectivity of $d$ gives a unique pair consisting of a scalar and a tensor, not a unique
expression for that tensor as a sum of pure tensors.

Source: This map is defined here to separate the scalar part in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, Lemma 4J.2, pp. 472–473. -/
def scalarLast : R × (A ⊗[R] V) →ₗ[R] A := (Algebra.linearMap R A).coprod (last i)

theorem scalarLast_apply (r : R) (z : A ⊗[R] V) :
    scalarLast i (r, z) = algebraMap R A r + last i z := by rfl

private abbrev T := TensorAlgebra R V
private abbrev eval := TensorAlgebra.lift R i

-- The nth truncation reads at most n final letters after the scalar part. It is defined
-- on the whole target, without supposing that arbitrary elements have finite word length.
private def readAt (d : A →ₗ[R] R × (A ⊗[R] V)) : ℕ → A →ₗ[R] T (R := R) (V := V)
  | 0 => (Algebra.linearMap R _).comp ((LinearMap.fst R _ _).comp d)
  | n + 1 => (Algebra.linearMap R _).comp ((LinearMap.fst R _ _).comp d) +
    (last (TensorAlgebra.ι R (M := V))).comp
      ((TensorProduct.map (readAt d n) LinearMap.id).comp ((LinearMap.snd R _ _).comp d))

private theorem read_scalar (d : A →ₗ[R] R × (A ⊗[R] V)) (hd : LeftInverse d (scalarLast i))
    (r : R) (n : ℕ) : readAt d n (algebraMap R A r) = algebraMap R _ r := by
  have h : d (algebraMap R A r) = (r, 0) := by simpa [scalarLast_apply] using hd (r, 0)
  cases n with
  | zero => change algebraMap R (TensorAlgebra R V) (d (algebraMap R A r)).1 = _; rw [h]
  | succ n =>
    change algebraMap R (TensorAlgebra R V) (d (algebraMap R A r)).1 +
      last (TensorAlgebra.ι R) ((TensorProduct.map (readAt d n) LinearMap.id)
        (d (algebraMap R A r)).2) = _
    rw [h]; simp

private theorem read_append (d : A →ₗ[R] R × (A ⊗[R] V)) (hd : LeftInverse d (scalarLast i))
    (a : A) (v : V) (n : ℕ) : readAt d (n + 1) (a * i v) = readAt d n a * TensorAlgebra.ι R v := by
  have h : d (a * i v) = (0, a ⊗ₜ[R] v) := by simpa [scalarLast_apply] using hd (0, a ⊗ₜ[R] v)
  change algebraMap R (TensorAlgebra R V) (d (a * i v)).1 +
    last (TensorAlgebra.ι R) ((TensorProduct.map (readAt d n) LinearMap.id) (d (a * i v)).2) = _
  rw [h]; simp

/-- **Unique scalar and final-letter decoding implies no tensor relations.**
Let $R$ be a commutative semiring, $A$ an associative unital $R$-algebra, $V$ an $R$-module,
and $i:V\to A$ an $R$-linear map. Define $d:R\times(A\otimes_R V)\to A$ by
$d(r,z)=r\,1_A+\mu_i(z)$, where $\mu_i(a\otimes v)=a\,i(v)$.
If $d$ admits an $R$-linear left inverse, then the canonical algebra homomorphism
$T_R(V)\to A$ extending $i$ is injective. Neither a grading nor generation is assumed.

Source: This ungraded injectivity criterion is derived here from the last-letter argument
in A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Lemma 4J.2, pp. 472–473. -/
theorem injective_lift_of_leftInverse (d : A →ₗ[R] R × (A ⊗[R] V))
    (hd : LeftInverse d (scalarLast i)) :
    Injective (TensorAlgebra.lift R i) := by
  let Good (t : T (R := R) (V := V)) := ∃ N : ℕ, ∀ n ≥ N, readAt d n (eval i t) = t
  have one : Good 1 := ⟨0, fun n _ ↦ by simpa using read_scalar i d hd 1 n⟩
  have right (t : T (R := R) (V := V)) : ∀ a, Good a → Good (a * t) := by
    induction t using TensorAlgebra.induction with
    | algebraMap r =>
        intro a ha; obtain ⟨N, hN⟩ := ha; refine ⟨N, fun n hn ↦ ?_⟩
        rw [← Algebra.commutes, ← Algebra.smul_def, map_smul, map_smul, hN n hn]
    | ι v =>
        intro a ha; obtain ⟨N, hN⟩ := ha; refine ⟨N + 1, fun n hn ↦ ?_⟩
        obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        rw [map_mul, TensorAlgebra.lift_ι_apply, read_append i d hd, hN n (by omega)]
    | mul b c hb hc => intro a ha; rw [← mul_assoc]; exact hc _ (hb _ ha)
    | add b c hb hc =>
        intro a ha; obtain ⟨N, hN⟩ := hb _ ha; obtain ⟨M, hM⟩ := hc _ ha
        refine ⟨max N M, fun n hn ↦ ?_⟩
        rw [mul_add, map_add, map_add, hN n ((le_max_left ..).trans hn),
          hM n ((le_max_right ..).trans hn)]
  have good (t : T (R := R) (V := V)) : Good t := by simpa using right t 1 one
  intro a b e; obtain ⟨N, hN⟩ := good a; obtain ⟨M, hM⟩ := good b
  exact (hN (max N M) (le_max_left ..)).symm.trans
    ((congrArg (readAt d (max N M)) e).trans (hM _ (le_max_right ..)))


section Words
variable (R V) in
private abbrev Parts := R × (TensorAlgebra R V ⊗[R] V)

-- Appending a generator acts on scalar/last-letter pairs on the right. Opposite
-- endomorphisms ensure that the order of the letters is not reversed.
private def appendOp : V →ₗ[R] (Module.End R (Parts R V))ᵐᵒᵖ :=
  let f : V →ₗ[R] Module.End R (Parts R V) :=
    { toFun := fun v ↦ (LinearMap.inr R _ _).comp
        (((TensorProduct.mk R (TensorAlgebra R V) V).flip v).comp
        (scalarLast (TensorAlgebra.ι R)))
      map_add' := by
        intro v w; apply LinearMap.ext; intro z
        exact Prod.ext (zero_add _).symm (TensorProduct.tmul_add ..)
      map_smul' := by
        intro r v; apply LinearMap.ext; intro z; apply Prod.ext
        · exact (smul_zero r).symm
        · exact TensorProduct.tmul_smul _ _ _ }
  (MulOpposite.opLinearEquiv R).toLinearMap.comp f
private def action (t : TensorAlgebra R V) := MulOpposite.unop (TensorAlgebra.lift R appendOp t)

private theorem product_action (t : TensorAlgebra R V) (z : Parts R V) :
    scalarLast (TensorAlgebra.ι R) (action t z) = scalarLast (TensorAlgebra.ι R) z * t := by
  induction t using TensorAlgebra.induction generalizing z with
  | algebraMap r =>
    change scalarLast _
      (MulOpposite.unop ((TensorAlgebra.lift R appendOp) (algebraMap R _ r)) z) = _
    rw [AlgHom.commutes]; change scalarLast _ (r • z) = _
    rw [map_smul, Algebra.smul_def, Algebra.commutes]
  | ι v =>
    unfold action; rw [TensorAlgebra.lift_ι_apply]
    change scalarLast (TensorAlgebra.ι R) (0, scalarLast (TensorAlgebra.ι R) z ⊗ₜ[R] v) = _
    simp [scalarLast_apply]
  | mul a b ha hb =>
    have e : action (a * b) z = action b (action a z) := by unfold action; rw [map_mul]; rfl
    rw [e]
    rw [hb, ha, mul_assoc]
  | add a b ha hb =>
    change scalarLast _ (action (a + b) z) = _
    have e : action (a + b) z = action a z + action b z := by unfold action; rw [map_add]; rfl
    rw [e, map_add, ha, hb, mul_add]

private def splitWord : TensorAlgebra R V →ₗ[R] Parts R V where
  toFun t := action t (1, 0)
  map_add' a b := by unfold action; rw [map_add]; rfl
  map_smul' r a := by unfold action; rw [map_smul]; rfl

private theorem split_scalar (k : R) : splitWord (algebraMap R (TensorAlgebra R V) k) = (k, 0) := by
  change MulOpposite.unop ((TensorAlgebra.lift R appendOp) (algebraMap R _ k)) _ = _
  rw [AlgHom.commutes]; change k • ((1, 0) : Parts R V) = _; simp
private theorem split_append (a : TensorAlgebra R V) (v : V) :
    splitWord (a * TensorAlgebra.ι R v) = (0, a ⊗ₜ[R] v) := by
  change action (a * TensorAlgebra.ι R v) (1, 0) = _
  unfold action; rw [map_mul, TensorAlgebra.lift_ι_apply]
  change (0, scalarLast (TensorAlgebra.ι R) (action a (1, 0)) ⊗ₜ[R] v) = _
  rw [product_action]; simp [scalarLast_apply]

/-- **A tensor decomposes uniquely into its scalar and last-letter tensor.** For any module
$V$ over a commutative semiring $R$, addition of scalars and right multiplication gives a
linear equivalence $R\times(T_R(V)\otimes_R V)\simeq T_R(V)$. Splitting a nonempty word
keeps its prefix and final letter, in that order. No basis or grading on $V$ is required.

Source: This basis-free scalar/last-letter equivalence is derived here from the tensor-word
decomposition used in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §4.J, Lemma 4J.2 and proof, pp. 472–473. -/
def wordEquiv : (R × (TensorAlgebra R V ⊗[R] V)) ≃ₗ[R] TensorAlgebra R V :=
  LinearEquiv.ofLinearMap (scalarLast (TensorAlgebra.ι R (M := V))) splitWord (by
    apply LinearMap.ext; intro t
    change scalarLast (TensorAlgebra.ι R) (action t (1, 0)) = t
    rw [product_action]; simp [scalarLast_apply]) (by
    apply LinearMap.ext; rintro ⟨k, z⟩
    change splitWord (scalarLast (TensorAlgebra.ι R) (k, z)) = _
    rw [scalarLast_apply, map_add, split_scalar]
    have e (z : TensorAlgebra R V ⊗[R] V) : splitWord (last (TensorAlgebra.ι R) z) = (0, z) := by
      induction z using TensorProduct.inductionOn with
      | tmul a v => rw [last_tmul, split_append]
      | add a b ha hb => rw [map_add, map_add, ha, hb]; exact Prod.ext (zero_add _) rfl
    rw [e]; exact Prod.ext (add_zero _) (zero_add _))

theorem wordEquiv_symm_append (a : TensorAlgebra R V) (v : V) :
    (wordEquiv (R := R) (V := V)).symm (a * TensorAlgebra.ι R v) = (0, a ⊗ₜ[R] v) :=
  split_append a v

end Words

private theorem scalarLast_natural (φ : TensorAlgebra R V →ₐ[R] A)
    (hφ : ∀ v, φ (TensorAlgebra.ι R v) = i v) (z : R × (TensorAlgebra R V ⊗[R] V)) :
    φ (scalarLast (TensorAlgebra.ι R) z) =
      scalarLast i (z.1, TensorProduct.map φ.toLinearMap LinearMap.id z.2) := by
  obtain ⟨r, z⟩ := z; rw [scalarLast_apply, scalarLast_apply, map_add, φ.commutes]
  apply congrArg (algebraMap R A r + ·)
  induction z using TensorProduct.inductionOn with
  | tmul a v => simp [hφ]
  | add a b ha hb => simpa only [map_add] using congrArg₂ (·+·) ha hb

/-- **Ungraded recognition requires both unique final letters and generation.**
Let $R$ be a commutative semiring, $A$ an associative unital $R$-algebra, $V$ an $R$-module,
and $i:V\to A$ an $R$-linear map. Define $d:R\times(A\otimes_R V)\to A$ by
$d(r,z)=r\,1_A+\mu_i(z)$, where $\mu_i(a\otimes v)=a\,i(v)$.
The canonical algebra homomorphism $T_R(V)\to A$ extending $i$ is bijective if and only if
$d$ is bijective and $i(V)$ generates $A$ as an $R$-algebra.

Source: This ungraded equivalence is derived here in connection with the graded criterion
in A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.J, Lemma 4J.2, pp. 472–473. -/
theorem bijective_lift_iff : Bijective (TensorAlgebra.lift R i) ↔
    Bijective (scalarLast i) ∧ Algebra.adjoin R (Set.range i) = ⊤ := by
  constructor
  · intro h
    let e := AlgEquiv.ofBijective (TensorAlgebra.lift R i) h
    let w := wordEquiv (R := R) (V := V)
    let p := (LinearEquiv.refl R R).prodCongr
      (TensorProduct.congr e.toLinearEquiv (LinearEquiv.refl R V))
    have comm (z : R × (TensorAlgebra R V ⊗[R] V)) : e (w z) = scalarLast i (p z) :=
      scalarLast_natural i (TensorAlgebra.lift R i) (TensorAlgebra.lift_ι_apply i) z
    refine ⟨?_, ?_⟩
    · have eq : ⇑(scalarLast i) = ⇑ ((p.symm.trans w).trans e.toLinearEquiv) := by
        funext a; obtain ⟨z, rfl⟩ := p.surjective a
        exact (comm z).symm.trans (by simp)
      exact eq ▸ ((p.symm.trans w).trans e.toLinearEquiv).bijective
    · rw [← TensorAlgebra.range_lift]; exact top_unique fun a _ ↦ h.surjective a
  · rintro ⟨h, hg⟩; let e := LinearEquiv.ofBijective (scalarLast i) h
    exact ⟨injective_lift_of_leftInverse i e.symm.toLinearMap e.symm_apply_apply,
      fun a ↦ (show a ∈ (TensorAlgebra.lift R i).range from by
        rw [TensorAlgebra.range_lift, hg]; trivial)⟩

section Grading
variable {K B W : Type*} [Field K] [Ring B] [Nontrivial B] [Algebra K B]
  [AddCommGroup W] [Module K W]
variable (𝒜 : ℕ → Submodule K B) [GradedAlgebra 𝒜] (𝒱 : ℕ → Submodule K W) [Decomposition 𝒱]
variable (j : W →ₗ[K] B)

omit [Nontrivial B] in
private theorem scalar_project (h𝒜 : 𝒜 0 = 1) (r : K) :
    GradedAlgebra.proj 𝒜 0 (algebraMap K B r) = algebraMap K B r := by
  apply decompose_of_mem_same; rw [h𝒜]; exact Submodule.mem_one.mpr ⟨r, rfl⟩

private theorem splitting (h𝒜 : 𝒜 0 = 1) (hi : Injective (last j))
    (hr : LinearMap.range (last j) = LinearMap.ker (GradedAlgebra.proj 𝒜 0)) :
    Bijective (scalarLast j) := by
  have hz (z : B ⊗[K] W) : GradedAlgebra.proj 𝒜 0 (last j z) = 0 :=
    LinearMap.mem_ker.mp (hr ▸ LinearMap.mem_range_self (last j) z)
  constructor
  · rintro ⟨k, z⟩ ⟨l, w⟩ e; rw [scalarLast_apply, scalarLast_apply] at e
    have eq := congrArg (GradedAlgebra.proj 𝒜 0) e
    simp only [map_add, scalar_project 𝒜 h𝒜, hz, add_zero] at eq
    obtain rfl : k = l := (algebraMap K B).injective eq
    exact Prod.ext rfl (hi (add_left_cancel e))
  · intro b
    let c := GradedAlgebra.proj 𝒜 0 b
    have hc : c ∈ 𝒜 0 := (decompose 𝒜 b 0).property
    obtain ⟨r, er⟩ := Submodule.mem_one.mp (h𝒜 ▸ hc)
    have rem : b - c ∈ LinearMap.range (last j) := by
      rw [hr, LinearMap.mem_ker, map_sub]; change c - GradedAlgebra.proj 𝒜 0 c = 0
      rw [show GradedAlgebra.proj 𝒜 0 c = c from decompose_of_mem_same 𝒜 hc, sub_self]
    obtain ⟨z, hz⟩ := rem; exact ⟨(r, z), by rw [scalarLast_apply, er, hz]; abel⟩

-- Each homogeneous generator used to contribute to degree n has degree at least one.
-- Project a tensor expression back to n before invoking the lower-degree induction.
omit [Nontrivial B] in
private theorem generates (h𝒜 : 𝒜 0 = 1) (h𝒱 : 𝒱 0 = ⊥) (hj : ∀ k, Set.MapsTo j (𝒱 k) (𝒜 k))
    (hr : LinearMap.ker (GradedAlgebra.proj 𝒜 0) ≤ LinearMap.range (last j)) :
    Surjective (TensorAlgebra.lift K j) := by
  let S := (TensorAlgebra.lift K j).range
  have gen (w : W) : j w ∈ S := ⟨TensorAlgebra.ι K w, TensorAlgebra.lift_ι_apply ..⟩
  have hom (n : ℕ) : ∀ b ∈ 𝒜 n, b ∈ S := by
    induction n using Nat.strong_induction_on with | ind n ih =>
    intro b hb; rcases n with _|n
    · obtain ⟨r, rfl⟩ := Submodule.mem_one.mp (h𝒜 ▸ hb); exact S.algebraMap_mem r
    · have hrb : b ∈ LinearMap.ker (GradedAlgebra.proj 𝒜 0) :=
        LinearMap.mem_ker.mpr (decompose_of_mem_ne 𝒜 hb (Nat.succ_ne_zero n))
      obtain ⟨z, ez⟩ := hr hrb
      have proj_mul (a : B) (v : W) : GradedAlgebra.proj 𝒜 (n + 1) (a * j v) ∈ S := by
        induction v using Decomposition.inductionOn 𝒱 with
        | zero => simp [S]
        | add v w hv hw => simpa only [map_add, mul_add] using S.add_mem hv hw
        | @homogeneous k w =>
          by_cases h : k ≤ n + 1
          · by_cases hk : k = 0
            · subst k; have e : w.val = 0 := (Submodule.mem_bot K).mp (h𝒱 ▸ w.property)
              simp [e, S]
            · change (decompose 𝒜 (a * j w.val) (n + 1) : B) ∈ S
              rw [coe_decompose_mul_of_right_mem_of_le 𝒜 (hj k w.2) h]
              exact S.mul_mem (ih _ (by omega) _ (decompose 𝒜 a _).property) (gen _)
          · change (decompose 𝒜 (a * j w.val) (n + 1) : B) ∈ S
            rw [coe_decompose_mul_of_right_mem_of_not_le 𝒜 (hj k w.2) h]; exact S.zero_mem
      have tensor (z : B ⊗[K] W) : GradedAlgebra.proj 𝒜 (n + 1) (last j z) ∈ S := by
        induction z using TensorProduct.inductionOn with
        | tmul a w => simpa only [last_tmul] using proj_mul a w
        | add z w hz hw => simpa only [map_add] using S.add_mem hz hw
      have mem := tensor z; rw [ez] at mem
      exact (show GradedAlgebra.proj 𝒜 (n + 1) b = b from decompose_of_mem_same 𝒜 hb) ▸ mem
  intro b; change b ∈ S
  exact Decomposition.inductionOn 𝒜 S.zero_mem (fun b ↦ hom _ _ b.2) (fun _ _ ↦ S.add_mem) b

/-- **Recognizing a tensor algebra from its positive-degree multiplication.** Let $A$ be
an associative nonnegatively graded algebra over a field $K$, with degree zero precisely
the scalars and nonzero unit. Let $V$ be a nonnegatively graded vector space with zero
degree-zero part, and let $i:V\to A$ be a degree-preserving linear map. If right multiplication
$a\otimes v\mapsto a\,i(v)$ is injective with image the elements of $A$ with zero scalar part,
the canonical algebra map $T_K(V)\to A$ extending $i$ is an isomorphism.
No dimension, boundedness or commutativity hypothesis on the positive pieces is needed.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.J, Lemma 4J.2, pp. 472–473. -/
def gradedEquiv (h𝒜 : 𝒜 0 = 1) (h𝒱 : 𝒱 0 = ⊥) (hj : ∀ n, Set.MapsTo j (𝒱 n) (𝒜 n))
    (hi : Injective (last j))
    (hr : LinearMap.range (last j) = LinearMap.ker (GradedAlgebra.proj 𝒜 0)) :
    TensorAlgebra K W ≃ₐ[K] B := by
  let e := LinearEquiv.ofBijective (scalarLast j) (splitting 𝒜 j h𝒜 hi hr)
  exact AlgEquiv.ofBijective (TensorAlgebra.lift K j)
    ⟨injective_lift_of_leftInverse j e.symm.toLinearMap e.symm_apply_apply,
      generates 𝒜 𝒱 j h𝒜 h𝒱 hj hr.ge⟩

theorem gradedEquiv_apply (h𝒜 h𝒱 hj hi hr) (t : TensorAlgebra K W) :
    gradedEquiv 𝒜 𝒱 j h𝒜 h𝒱 hj hi hr t = TensorAlgebra.lift K j t := by rfl

@[simp] theorem gradedEquiv_ι (h𝒜 h𝒱 hj hi hr) (v : W) :
    gradedEquiv 𝒜 𝒱 j h𝒜 h𝒱 hj hi hr (TensorAlgebra.ι K v) = j v := by
  rw [gradedEquiv_apply, TensorAlgebra.lift_ι_apply]

end Grading
end TensorAlgebra.Recognition
