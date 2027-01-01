/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Presentation
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import MathlibExt.RepresentationTheory.GroupAlgebraAugmentationIdeal
import Mathlib.Tactic.Abel

/-!
# Fox calculus and presentations of augmentation ideals

We use left modules. A homomorphism from the free group specifies where to evaluate the
word derivatives. The two maps of a presentation are indexed by its relators and generators,
respectively; only the generators need to form a finite set.

## References

R. H. Fox, *Free differential calculus. I. Derivation in the free group ring*,
Ann. of Math. 57 (1953), 547–560, formalized here.
-/

namespace MathlibExt.GroupTheory.FoxCalculus

open MonoidAlgebra groupCohomology
open WantedExt.RepresentationTheory.AugmentationIdeal (augmentationIdeal)

variable {X G : Type*} [Group G]

/-- **Cocycles on a free group.** Let $X$ be any set, and let the free group $F(X)$ act on an
abelian group $A$ by additive automorphisms. For each function $v : X \to A$ there is exactly
one map $d : F(X) \to A$ with $d(x)=v(x)$ on the generators and $d(gh)=g \cdot d(h)+d(g)$ for
all $g,h \in F(X)$. -/
public theorem existsUnique_cocycle {A : Type*} [AddCommGroup A] [DistribMulAction (FreeGroup X) A]
    (v : X → A) :
    ∃! d : FreeGroup X → A, IsCocycle₁ d ∧ ∀ x, d (FreeGroup.of x) = v x := by
  let f : FreeGroup X →* Equiv.Perm A := FreeGroup.lift fun x =>
    (MulAction.toPerm (FreeGroup.of x)).trans (Equiv.addRight (v x))
  have aff (g : FreeGroup X) (a : A) : f g a = g • a + f g 0 := by
    induction g using FreeGroup.induction_on generalizing a with
    | one => simp
    | of x => simp [f]
    | inv_of x _ =>
      have inv (b : A) : f (FreeGroup.of x)⁻¹ b = (FreeGroup.of x)⁻¹ • (b - v x) := by
        rw [map_inv, Equiv.Perm.inv_eq_iff_eq]
        simp [f]
      rw [inv, inv, smul_sub, zero_sub, smul_neg, sub_eq_add_neg]
    | mul g h hg hh =>
      rw [map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hg, hh, hg (f h 0), mul_smul,
        smul_add, add_assoc]
  have hc : IsCocycle₁ (fun g => f g 0) := by
    intro g h
    change f (g * h) 0 = g • f h 0 + f g 0
    rw [map_mul, Equiv.Perm.mul_apply, aff]
  have hv (x : X) : f (FreeGroup.of x) 0 = v x := by simp [f]
  refine ⟨_, ⟨hc, hv⟩, ?_⟩
  rintro d ⟨hd, hdv⟩
  funext g
  induction g using FreeGroup.induction_on with
  | one => exact (map_one_of_isCocycle₁ hd).trans (map_one_of_isCocycle₁ hc).symm
  | of x => exact (hdv x).trans (hv x).symm
  | inv_of x ih =>
    apply MulAction.injective (FreeGroup.of x)
    exact (map_inv_of_isCocycle₁ hd _).trans ((congrArg Neg.neg ih).trans
      (map_inv_of_isCocycle₁ hc _).symm)
  | mul g h hg hh => exact (hd g h).trans (by rw [hg, hh]; exact (hc g h).symm)

section Words

variable (R : Type*) [Ring R] [DecidableEq X]

/-- **Evaluated Fox derivative.** Let $R$ be a ring, $X$ a set with decidable equality, $G$ a
group and $\varphi : F(X) \to G$ a homomorphism from the free group. For $x \in X$, the Fox
derivative $D_x^\varphi : F(X) \to R[G]$ is the cocycle taking the value $1$ on $x$ and $0$ on
each other generator. The action of a word $w$ is left multiplication by the basis element
$\varphi(w)$ of the group ring.

Source: R. H. Fox, *Free differential calculus. I. Derivation in the free group ring*,
Ann. of Math. 57 (1953), 547–560, formalized here. -/
@[expose] public noncomputable def deriv (φ : FreeGroup X →* G) (x : X) : FreeGroup X → R[G] :=
  letI := DistribMulAction.compHom R[G] ((of R G).comp φ)
  (existsUnique_cocycle (fun y => if y = x then (1 : R[G]) else 0)).exists.choose

/-- **Characterization of the Fox derivative.** Let $R$ be a ring, $X$ a set with decidable
equality, $G$ a group and $\varphi : F(X) \to G$ a homomorphism from the free group. For
$x \in X$, a map $d : F(X) \to R[G]$ equals the evaluated Fox derivative $D_x^\varphi$ if and
only if $d(gh)=d(g)+\varphi(g)d(h)$ for all words $g,h$ and $d(y)$ on each generator $y$ is $1$
if $y=x$ and $0$ otherwise.

Source: R. H. Fox, *Free differential calculus. I. Derivation in the free group ring*,
Ann. of Math. 57 (1953), 547–560, formalized here. -/
public theorem eq_deriv_iff (φ : FreeGroup X →* G) (x : X) (d : FreeGroup X → R[G]) :
    d = deriv R φ x ↔ (∀ a b, d (a * b) = d a + of R G (φ a) * d b) ∧
      ∀ y, d (FreeGroup.of y) = if y = x then 1 else 0 := by
  let _ := DistribMulAction.compHom R[G] ((of R G).comp φ)
  have h := existsUnique_cocycle (fun y => if y = x then (1 : R[G]) else 0)
  constructor
  · rintro rfl
    exact ⟨fun a b => (h.exists.choose_spec.1 a b).trans (add_comm _ _), h.exists.choose_spec.2⟩
  · rintro ⟨hm, hv⟩
    exact h.unique ⟨fun a b => (hm a b).trans (add_comm _ _), hv⟩ h.exists.choose_spec

variable {R}

private theorem deriv_mul (φ : FreeGroup X →* G) (x : X) (a b : FreeGroup X) :
    deriv R φ x (a * b) = deriv R φ x a + of R G (φ a) * deriv R φ x b :=
  ((eq_deriv_iff R φ x _).mp rfl).1 a b

private theorem deriv_of (φ : FreeGroup X →* G) (x y : X) :
    deriv R φ x (FreeGroup.of y) = if y = x then 1 else 0 :=
  ((eq_deriv_iff R φ x _).mp rfl).2 y

@[simp] private theorem deriv_one (φ : FreeGroup X →* G) (x : X) : deriv R φ x 1 = 0 := by
  simpa [← one_def] using deriv_mul (R := R) φ x 1 1

private theorem deriv_inv (φ : FreeGroup X →* G) (x : X) (a : FreeGroup X) :
    deriv R φ x a⁻¹ = -(of R G (φ a⁻¹) * deriv R φ x a) := by
  have h := deriv_mul (R := R) φ x a⁻¹ a
  rw [inv_mul_cancel, deriv_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- **Change of target for Fox derivatives.** Let $R$ be a ring, $X$ a set with decidable
equality and $G,H$ groups. Given homomorphisms $\varphi : F(X) \to G$ and $\psi : G \to H$, for
any $x \in X$ and word $w$ in the free group $F(X)$, the Fox derivative
$D_x^{\psi \circ \varphi}(w)$ is the image of $D_x^\varphi(w)$ under the ring map
$R[G] \to R[H]$ induced by $\psi$.

Source: R. H. Fox, *Free differential calculus. I. Derivation in the free group ring*,
Ann. of Math. 57 (1953), 547–560, formalized here. -/
public theorem deriv_comp {H : Type*} [Group H] (φ : FreeGroup X →* G) (ψ : G →* H)
    (x : X) (w : FreeGroup X) :
    deriv R (ψ.comp φ) x w = mapDomainRingHom R ψ (deriv R φ x w) := by
  symm
  refine congrFun ((eq_deriv_iff R (ψ.comp φ) x (fun a => mapDomainRingHom R ψ
    (deriv R φ x a))).mpr ⟨?_, ?_⟩) w
  · intro a b
    simp only [deriv_mul, map_add, map_mul, MonoidHom.comp_apply, of_apply,
      mapDomainRingHom_apply, mapDomain_single]
  · intro y
    by_cases h : y = x <;> simp [deriv_of, h]

/-- **Fox's fundamental formula.** Let $R$ be a ring, $X$ a finite set with decidable equality,
$G$ a group and $\varphi : F(X) \to G$ a homomorphism from the free group. For every word
$w \in F(X)$ the evaluated Fox derivatives satisfy the following identity in the group ring
$R[G]$, with the empty sum interpreted as zero:

$$
\varphi(w)-1 = \sum_{x \in X} D_x^\varphi(w)(\varphi(x)-1).
$$

Source: R. H. Fox, *Free differential calculus. I. Derivation in the free group ring*,
Ann. of Math. 57 (1953), 547–560, formalized here. -/
public theorem fundamental [Fintype X] (φ : FreeGroup X →* G) (w : FreeGroup X) :
    of R G (φ w) - 1 = ∑ x, deriv R φ x w * (of R G (φ (FreeGroup.of x)) - 1) := by
  induction w using FreeGroup.induction_on with
  | one => simp [← one_def]
  | of y => simp [deriv_of]
  | inv_of y h =>
    simp only [deriv_inv, neg_mul, Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum, ← h]
    rw [mul_sub, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one, mul_one]
    abel
  | mul a b ha hb =>
    simp only [deriv_mul, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ← ha, ← hb]
    rw [mul_sub, mul_one, ← map_mul, ← map_mul]
    abel

end Words

variable {R : Type*} [CommRing R]

section GroupRing

variable [DecidableEq X]

/-- **Linear Fox derivative.** Let $R$ be a commutative ring and $X$ a set with decidable
equality. For $x \in X$, the linear Fox derivative $D_x$ is the $R$-linear endomorphism of the
free group ring $R[F(X)]$ that sends each basis word $w$ to its Fox derivative
$D_x^{\mathrm{id}}(w)$ evaluated at the identity homomorphism of $F(X)$.

Source: R. H. Fox, *Free differential calculus. I. Derivation in the free group ring*,
Ann. of Math. 57 (1953), 547–560, formalized here. -/
@[expose] public noncomputable def linearDeriv (R : Type*) [CommRing R] (x : X) :
    R[FreeGroup X] →ₗ[R] R[FreeGroup X] :=
  Finsupp.linearCombination R (deriv R (MonoidHom.id _) x) ∘ₗ (coeffLinearEquiv R).toLinearMap

private theorem linearDeriv_single (x : X) (g : FreeGroup X) (c : R) :
    linearDeriv R x (single g c) = c • deriv R (MonoidHom.id _) x g := by
  simp [linearDeriv, coeff_single]

/-- **Product rule in a free group ring.** Let $R$ be a commutative ring, $X$ a set with
decidable equality and $x \in X$. For all $a,b$ in the free group ring $R[F(X)]$, the linear Fox
derivative satisfies $D_x(ab)=\varepsilon(b)D_x(a)+aD_x(b)$, where $\varepsilon$ sums the
coefficients.

Source: R. H. Fox, *Free differential calculus. I. Derivation in the free group ring*,
Ann. of Math. 57 (1953), 547–560, formalized here. -/
public theorem linearDeriv_mul (x : X) (a b : R[FreeGroup X]) :
    linearDeriv R x (a * b) = Bialgebra.counitAlgHom R _ b • linearDeriv R x a +
      a * linearDeriv R x b := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a a' ha ha' => rw [add_mul, map_add, ha, ha', map_add, smul_add, add_mul]; abel
  | single g c =>
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp
    | add b b' hb hb' =>
      simp only [mul_add, map_add, add_smul, hb, hb']
      abel
    | single h d =>
      rw [single_mul_single, linearDeriv_single, linearDeriv_single, linearDeriv_single, deriv_mul]
      simp only [MonoidHom.id_apply, of_apply, Bialgebra.counitAlgHom_apply, counit_single,
        smul_add]
      rw [show single g c = c • single g (1 : R) by simp [MonoidAlgebra.smul_single]]
      rw [mul_smul_comm, smul_mul_assoc, smul_smul, smul_smul]
      simp [mul_comm d c]

private theorem linearDeriv_sum [Fintype X] (b : X → R[FreeGroup X]) (x : X) :
    linearDeriv R x (∑ y, b y * (of R _ (FreeGroup.of y) - 1)) = b x := by
  have key (y : X) : linearDeriv R x (b y * (of R _ (FreeGroup.of y) - 1)) =
      if y = x then b y else 0 := by
    rw [linearDeriv_mul, map_sub, map_sub, of_apply, one_def, linearDeriv_single,
      linearDeriv_single, deriv_of, deriv_one]
    simp only [Bialgebra.counitAlgHom_apply, counit_single, one_smul, sub_self, zero_smul,
      zero_add, sub_zero]
    split_ifs <;> simp
  rw [map_sum]
  simp only [key, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end GroupRing

section Augmentation

variable [Fintype X]

private theorem range_boundary (φ : FreeGroup X →* G) (hφ : Function.Surjective φ) :
    LinearMap.range (Fintype.linearCombination R[G] fun x => of R G (φ (FreeGroup.of x)) - 1) =
      (augmentationIdeal G R).val.2 := by
  classical
  let ε := Bialgebra.counitAlgHom R R[G]
  apply le_antisymm
  · rintro _ ⟨b, rfl⟩
    change ε _ = 0
    rw [Fintype.linearCombination_apply, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [smul_eq_mul, map_mul, map_sub, map_one]
    simp [ε]
  · intro y hy
    have key (z : R[G]) : ∃ a : X → R[G], z - algebraMap R R[G] (ε z) =
        ∑ x, a x * (of R G (φ (FreeGroup.of x)) - 1) := by
      induction z using MonoidAlgebra.induction_linear with
      | zero => exact ⟨0, by simp⟩
      | add p q hp hq =>
        obtain ⟨a, ha⟩ := hp
        obtain ⟨b, hb⟩ := hq
        refine ⟨a + b, ?_⟩
        simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, ← ha, ← hb]
        abel
      | single g c =>
        obtain ⟨w, rfl⟩ := hφ g
        refine ⟨fun x => c • deriv R φ x w, ?_⟩
        simp only [smul_mul_assoc, ← Finset.smul_sum, ← fundamental, smul_sub]
        simp [ε, Algebra.algebraMap_eq_smul_one]
    obtain ⟨a, ha⟩ := key y
    have hy' : ε y = 0 := hy
    rw [hy', map_zero, sub_zero] at ha
    exact ⟨a, by simpa only [Fintype.linearCombination_apply, smul_eq_mul] using ha.symm⟩

/-- **Unique expansion in the free augmentation ideal.** Let $R$ be a commutative ring and
$F(X)$ the free group on a finite set $X$. For each $a \in R[F(X)]$ with coefficient sum zero,
there is exactly one family $(b_x)_{x \in X}$ in $R[F(X)]$ such that

$$
a = \sum_{x \in X} b_x(x-1).
$$

For $X$ empty this is the empty sum, equal to zero.

Source: R. H. Fox, *Free differential calculus. I. Derivation in the free group ring*,
Ann. of Math. 57 (1953), 547–560, formalized here. -/
public theorem existsUnique_expansion (a : R[FreeGroup X])
    (ha : a ∈ (augmentationIdeal (FreeGroup X) R).val.2) :
    ∃! b : X → R[FreeGroup X], a = ∑ x, b x * (of R _ (FreeGroup.of x) - 1) := by
  classical
  rw [← range_boundary (MonoidHom.id (FreeGroup X)) Function.surjective_id] at ha
  obtain ⟨b, rfl⟩ := ha
  simp only [Fintype.linearCombination_apply, MonoidHom.id_apply, smul_eq_mul]
  refine ⟨b, rfl, fun c hc => funext fun x => ?_⟩
  exact (linearDeriv_sum c x).symm.trans ((congrArg (linearDeriv R x) hc.symm).trans
    (linearDeriv_sum b x))

end Augmentation

section Relations

variable [DecidableEq X] (P : Group.Presentation G X)

private theorem deriv_mem_of_mem_ker (S : Submodule R[G] (X → R[G]))
    (hS : ∀ r ∈ P.rel, (fun x => deriv R P.lift x r) ∈ S)
    (n : FreeGroup X) (hn : n ∈ P.lift.ker) : (fun x => deriv R P.lift x n) ∈ S := by
  rw [P.ker_lift] at hn
  have kill {a : FreeGroup X} (ha : a ∈ Subgroup.normalClosure P.rel) : P.lift a = 1 := by
    rwa [← MonoidHom.mem_ker, P.ker_lift]
  induction hn using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨r, hr, hconj⟩ := Group.mem_conjugatesOfSet_iff.mp hy
    obtain ⟨w, rfl⟩ := isConj_iff.mp hconj
    convert S.smul_mem (of R G (P.lift w)) (hS r hr) using 1
    funext x
    rw [Pi.smul_apply, smul_eq_mul, deriv_mul, deriv_mul, deriv_inv, map_mul,
      P.lift_rel_eq_one hr, mul_one, mul_neg, ← mul_assoc, ← map_mul, ← map_mul,
      mul_inv_cancel, map_one, map_one, one_mul]
    abel
  | one => simp only [deriv_one]; exact S.zero_mem
  | mul a b ha _ iha ihb =>
    convert S.add_mem iha ihb using 1
    funext x
    rw [Pi.add_apply, deriv_mul, kill ha, map_one, one_mul]
  | inv a ha iha =>
    convert S.neg_mem iha using 1
    funext x
    rw [Pi.neg_apply, deriv_inv, map_inv, kill ha, inv_one, map_one, one_mul]

private theorem projected_deriv_mem (S : Submodule R[G] (X → R[G]))
    (hS : ∀ r ∈ P.rel, (fun x => deriv R P.lift x r) ∈ S)
    (a : R[FreeGroup X]) (ha : mapDomainRingHom R P.lift a = 0) :
    (fun x => mapDomainRingHom R P.lift (linearDeriv R x a)) ∈ S := by
  let σ := Function.surjInv P.lift_surjective
  have key (z : R[FreeGroup X]) : (fun x => mapDomainRingHom R P.lift
      (linearDeriv R x (z - mapDomain σ (mapDomain P.lift z)))) ∈ S := by
    induction z using MonoidAlgebra.induction_linear with
    | zero => simp only [mapDomain_zero, sub_zero, map_zero]; exact S.zero_mem
    | add b c hb hc =>
      rw [mapDomain_add, mapDomain_add, add_sub_add_comm]
      convert S.add_mem hb hc using 1
      funext x
      rw [Pi.add_apply, map_add, map_add]
    | single g c =>
      rw [mapDomain_single, mapDomain_single]
      let s := σ (P.lift g)
      have hs : s⁻¹ * g ∈ P.lift.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, Function.surjInv_eq P.lift_surjective,
          inv_mul_cancel]
      convert S.smul_mem (single (P.lift s) c) (deriv_mem_of_mem_ker P S hS _ hs) using 1
      funext x
      have project (w : FreeGroup X) :
          mapDomainRingHom R P.lift (linearDeriv R x (single w c)) = c • deriv R P.lift x w := by
        rw [linearDeriv_single]
        change mapDomainAlgHom R R P.lift (c • deriv R (MonoidHom.id _) x w) = _
        rw [map_smul]
        exact congrArg (c • ·) (deriv_comp (R := R) (MonoidHom.id _) P.lift x w).symm
      rw [Pi.smul_apply, smul_eq_mul, map_sub, map_sub, project, project]
      change c • deriv R P.lift x g - c • deriv R P.lift x s = _
      have hm := deriv_mul (R := R) P.lift x s (s⁻¹ * g)
      rw [mul_inv_cancel_left] at hm
      rw [hm, smul_add, add_sub_cancel_left, ← smul_mul_assoc, of_apply,
        MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  have h := key a
  have h0 : mapDomain P.lift a = 0 := ha
  rwa [h0, mapDomain_zero, sub_zero] at h

/-- **Fox presentation of the augmentation ideal.** Let $R$ be a commutative ring and $G$ a
group with presentation $\langle X \mid T \rangle$, where $X$ is a finite set with decidable
equality and $T$ is any set of words in the free group $F(X)$. Write $\pi : F(X) \to G$ for the
presentation map. Consider the left $R[G]$-linear maps

$$
R[G]^{(T)} \xrightarrow{d_2} R[G]^X \xrightarrow{d_1} R[G]
$$

with $d_2(e_r)=(D_x^\pi(r))_{x \in X}$ the vector of evaluated Fox derivatives of each relator
$r$, and $d_1(e_x)=\pi(x)-1$ for each generator $x$. Here $e_r,e_x$ denote the corresponding
basis vectors, and the module on $T$ uses finite support. Either indexing set may be empty.

Then $\ker d_1=\operatorname{im} d_2$ and $\operatorname{im} d_1$ is the augmentation ideal of
$R[G]$, the kernel of the coefficient sum.

Source: R. H. Fox, *Free differential calculus. I. Derivation in the free group ring*,
Ann. of Math. 57 (1953), 547–560, formalized here. -/
public theorem presentation_exact (R : Type*) [CommRing R] [Fintype X] :
    let d₁ := Fintype.linearCombination R[G] fun x => of R G (P.lift (FreeGroup.of x)) - 1
    let d₂ := Finsupp.linearCombination R[G] fun r : P.rel => fun x => deriv R P.lift x r
    Function.Exact d₂ d₁ ∧ LinearMap.range d₁ = (augmentationIdeal G R).val.2 := by
  intro d₁ d₂
  refine ⟨?_, range_boundary P.lift P.lift_surjective⟩
  rw [LinearMap.exact_iff, Finsupp.range_linearCombination]
  apply le_antisymm
  · intro a ha
    have lift (x : X) : ∃ b : R[FreeGroup X], mapDomainRingHom R P.lift b = a x := by
      obtain ⟨f, hf⟩ := Finsupp.mapDomain_surjective P.lift_surjective (a x).coeff
      exact ⟨.ofCoeff f, congrArg ofCoeff hf⟩
    choose b hb using lift
    let z := ∑ x, b x * (of R _ (FreeGroup.of x) - 1)
    have hz : mapDomainRingHom R P.lift z = 0 := by
      simp only [z, map_sum, map_mul, map_sub, map_one, hb]
      simpa only [d₁, Fintype.linearCombination_apply, smul_eq_mul, of_apply,
        mapDomainRingHom_apply, mapDomain_single] using LinearMap.mem_ker.mp ha
    let S := Submodule.span R[G] (Set.range fun r : P.rel => fun x => deriv R P.lift x r)
    have hs : ∀ r ∈ P.rel, (fun x => deriv R P.lift x r) ∈ S :=
      fun r hr => Submodule.subset_span ⟨⟨r, hr⟩, rfl⟩
    simpa only [z, linearDeriv_sum, hb] using projected_deriv_mem P S hs z hz
  · apply Submodule.span_le.mpr
    rintro _ ⟨r, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Fintype.linearCombination_apply]
    simp only [smul_eq_mul, ← fundamental, P.lift_rel_eq_one r.property, map_one, sub_self]

end Relations

end MathlibExt.GroupTheory.FoxCalculus
