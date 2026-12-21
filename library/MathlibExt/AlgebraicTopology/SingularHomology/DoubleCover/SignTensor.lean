/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.DoubleCover.Exact
public import Mathlib.RepresentationTheory.Coinvariants
import Mathlib.Data.Int.Order.Units
import MathlibExt.Algebra.Homology.CyclicModuleHomology

/-!
# Tensoring the singular chains of a double cover with the sign line

For a commutative ring $R$ and an $R$-module $V$, form the coinvariants of
$C_*(E;V)\otimes_R R_{\rm sign}$. On a pure tensor the nonidentity element of
$\mathbb Z^\times$ exchanges the sheets of the chain and negates the scalar on the sign line.

## References

* Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, §3.H, Example 3H.3, printed pp. 329–330.
-/

public noncomputable section

open CategoryTheory Limits HomologicalComplex Representation
open scoped TensorProduct

universe u

namespace DoubleCover.Exchange

variable {E X : TopCat.{u}} {p : E ⟶ X} (c : DoubleCover.Exchange p)
variable {R : Type u} [CommRing R] (V : ModuleCat.{u} R)

def deckAction (n : ℕ) : Representation R ℤˣ ((chains V E).X n) where
  toFun g := if g = 1 then 1 else ((c.swapChains V).f n).hom
  map_one' := ite_eq_left rfl
  map_mul' g h := by
    rcases Int.units_eq_one_or g with rfl | rfl <;> rcases Int.units_eq_one_or h with rfl | rfl <;>
      simp only [one_mul, mul_neg, mul_one, neg_neg, ↓reduceIte, neg_units_ne_self]
    apply LinearMap.ext; intro z; apply (c.paired V n).injective
    change c.paired V n z = c.paired V n ((c.swapChains V).f n ((c.swapChains V).f n z))
    rw [paired_swap, paired_swap, Prod.swap_swap]

abbrev signLine (R : Type*) [CommRing R] : Representation R ℤˣ R :=
  (Algebra.lsmul R R R).toMonoidHom.comp ((Int.castRingHom R).toMonoidHom.comp (Units.coeHom ℤ))

abbrev diagonal (n : ℕ) := (c.deckAction V n).tprod (signLine R)

abbrev signTerm (n : ℕ) := (c.diagonal V n).Coinvariants

private abbrev quotientMap (n : ℕ) := Coinvariants.mk (c.diagonal V n)

abbrev pureClass (n : ℕ) (z : (chains V E).X n) (a : R) : c.signTerm V n :=
  Coinvariants.mk (c.diagonal V n) (z ⊗ₜ[R] a)

/-- **A lifted simplex with a signed coefficient.**
Let $E\to X$ be a double cover, $R$ a commutative ring and $V$ an $R$-module. A chain
$z\in C_n(E;V)$ maps to $[z\otimes 1]$ in the coinvariants of
$C_n(E;V)\otimes_R R_{\rm sign}$. This map is surjective. The sheet exchange acts on the
sign line by $a\mapsto-a$, so exchanging $z$ negates its class.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.H, Example 3H.3, printed pp. 329–330, for the integral calculation
$R=V=\mathbb Z$. The statement with general $R$ and $V$ is derived here. -/
def signClass (n : ℕ) : (chains V E).X n →ₗ[R] c.signTerm V n :=
  c.quotientMap V n ∘ₗ (TensorProduct.rid R _).symm.toLinearMap

lemma signClass_tmul (n : ℕ) (z : (chains V E).X n) : c.signClass V n z =
    Coinvariants.mk (c.diagonal V n) (z ⊗ₜ[R] (1 : R)) := by unfold signClass; rfl

lemma signClass_surj (n : ℕ) : Function.Surjective (c.signClass V n) :=
  (Coinvariants.mk_surjective _).comp (TensorProduct.rid R _).symm.surjective

private lemma generator_action (n : ℕ) (z : (chains V E).X n) (a : R) :
    c.diagonal V n (-1) (z ⊗ₜ[R] a) = ((c.swapChains V).f n z) ⊗ₜ[R] (-a) := by
  rw [diagonal, Representation.tprod_apply, TensorProduct.map_tmul]
  have e : c.deckAction V n (-1) = ((c.swapChains V).f n).hom := by
    simp [deckAction, show (-1 : ℤˣ) ≠ 1 by decide]
  rw [e]; congr 1; change ((↑(-1 : ℤ) : R) * a) = -a; simp

lemma signClass_swap (n : ℕ) (z : (chains V E).X n) :
    c.signClass V n ((c.swapChains V).f n z) = - c.signClass V n z := by
  have h := Coinvariants.mk_self_apply (c.diagonal V n) (-1) (z ⊗ₜ[R] (1 : R))
  rw [generator_action, TensorProduct.tmul_neg, map_neg] at h
  exact neg_eq_iff_eq_neg.mp h

private def comparison (n : ℕ) : c.signTerm V n →ₗ[R] (signed V p).X n :=
  Coinvariants.lift (c.diagonal V n)
    (((c.difference V).f n).hom ∘ₗ (TensorProduct.rid R _).toLinearMap)
    (fun g => by
      rcases Int.units_eq_one_or g with rfl | rfl
      · rw [map_one]; rfl
      · apply TensorProduct.ext; apply LinearMap.ext; intro z; apply LinearMap.ext; intro a
        change (c.difference V).f n ((TensorProduct.rid R _) (c.diagonal V n (-1) (z ⊗ₜ[R] a))) = _
        rw [generator_action, TensorProduct.rid_tmul]
        change ((c.difference V).f n).hom ((-a) • _) = ((c.difference V).f n).hom (a • z)
        rw [map_smul, map_smul, c.difference_swap, neg_smul, smul_neg, neg_neg])

private lemma comparison_class (n : ℕ) (z : (chains V E).X n) :
    c.comparison V n (c.signClass V n z) = (c.difference V).f n z := by
  rw [signClass_tmul, comparison, Coinvariants.lift_mk]
  change (c.difference V).f n ((TensorProduct.rid R _) (z ⊗ₜ[R] (1 : R))) = _
  rw [TensorProduct.rid_tmul, one_smul]

private lemma comparison_bijective (n : ℕ) : Function.Bijective (c.comparison V n) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro t ht; obtain ⟨z, rfl⟩ := c.signClass_surj V n t
    rw [comparison_class] at ht
    obtain ⟨y, rfl⟩ := (c.difference_zero_iff_norm V n z).mp ht
    rw [map_add, signClass_swap, add_neg_cancel]
  · intro y; obtain ⟨z, rfl⟩ := c.difference_surjective V n y
    exact ⟨_, c.comparison_class V n z⟩

private def tensorBoundary (i j : ℕ) : (c.diagonal V i).IntertwiningMap (c.diagonal V j) :=
  let d : (c.deckAction V i).IntertwiningMap (c.deckAction V j) := {
    toLinearMap := ((chains V E).d i j).hom
    isIntertwining' g := by
      rcases Int.units_eq_one_or g with rfl | rfl
      · rw [map_one, map_one]; rfl
      · apply LinearMap.ext; intro z
        change ((chains V E).d i j).hom ((c.deckAction V i (-1)) z) =
          (c.deckAction V j (-1)) (((chains V E).d i j).hom z)
        simp only [deckAction, MonoidHom.coe_mk, OneHom.coe_mk, neg_units_ne_self, ↓reduceIte]
        exact ConcreteCategory.congr_hom ((c.swapChains V).comm i j) z }
  d.rTensor (signLine R)

def bd (i j : ℕ) : ModuleCat.of R (c.signTerm V i) ⟶ ModuleCat.of R (c.signTerm V j) :=
  ModuleCat.ofHom (Coinvariants.map _ _ (c.tensorBoundary V i j))

private lemma bd_class (i j : ℕ) (z : (chains V E).X i) :
    c.bd V i j (c.signClass V i z) = c.signClass V j ((chains V E).d i j z) := by
  rw [signClass_tmul, signClass_tmul]
  apply Coinvariants.map_mk

/-- **Sign coefficients as a complex of tensor coinvariants.**
Let $E\to X$ be a double cover, $R$ a commutative ring and $V$ an $R$-module. Tensor
$C_*(E;V)$ over $R$ with the sign line $R_{\rm sign}$ and take coinvariants. The nonidentity
sheet element acts by exchanging the chain and negating $a\in R$ on the sign line. The
boundary sends $[z\otimes a]$ to $[\partial z\otimes a]$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.H, Example 3H.3, printed pp. 329–330, for the integral calculation
$R=V=\mathbb Z$. The statement with general $R$ and $V$ is derived here. -/
@[expose]
def signComplex : ChainComplex (ModuleCat.{u} R) ℕ where
  X n := ModuleCat.of R (c.signTerm V n)
  d := c.bd V
  shape i j h := ModuleCat.hom_ext (LinearMap.ext fun x => by
    obtain ⟨z, rfl⟩ := c.signClass_surj V i x
    rw [bd_class, (chains V E).shape i j h]; exact map_zero _)
  d_comp_d' i j k _ _ := ModuleCat.hom_ext (LinearMap.ext fun x => by
    obtain ⟨z, rfl⟩ := c.signClass_surj V i x
    change c.bd V j k (c.bd V i j (c.signClass V i z)) = 0
    have h : (chains V E).d j k ((chains V E).d i j z) = 0 :=
      ConcreteCategory.congr_hom ((chains V E).d_comp_d i j k) z
    rw [bd_class, bd_class, h, map_zero])

theorem signComplex_d_pureClass (i j : ℕ) (z : (chains V E).X i) (a : R) :
    (c.signComplex V).d i j (c.pureClass V i z a) = c.pureClass V j ((chains V E).d i j z) a :=
  by
    change Coinvariants.map _ _ _ (Coinvariants.mk _ _) = Coinvariants.mk _ _
    rw [Coinvariants.map_mk]; rfl

/-- **The sign tensor complex is the anti-invariant complex.**
For a double cover $E\to X$ with sheet exchange $\tau$, let $R$ be a commutative ring and
$V$ an $R$-module. The coinvariants of $C_*(E;V)\otimes_R R_{\rm sign}$ are isomorphic as a
chain complex to the anti-invariant subcomplex of $C_*(E;V)$. The isomorphism sends
$[z\otimes a]$ to $a(z-\tau z)$, where $a\in R$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.H, Example 3H.3, printed pp. 329–330, for the integral calculation
$R=V=\mathbb Z$. The statement with general $R$ and $V$ is derived here. -/
def signIso : c.signComplex V ≅ signed V p := HomologicalComplex.Hom.isoOfComponents
  (fun n => (LinearEquiv.ofBijective (c.comparison V n) (c.comparison_bijective V n)).toModuleIso)
  (fun i j _ => ModuleCat.hom_ext (LinearMap.ext fun x => by
    obtain ⟨z, rfl⟩ := c.signClass_surj V i x
    change (signed V p).d i j (c.comparison V i (c.signClass V i z)) =
      c.comparison V j (c.bd V i j (c.signClass V i z))
    rw [bd_class, comparison_class, comparison_class]
    exact ConcreteCategory.congr_hom ((c.difference V).comm i j) z))

lemma signIso_tmul (n : ℕ) (z : (chains V E).X n) (a : R) :
    (c.signIso V).hom.f n (c.pureClass V n z a) =
      a • (c.difference V).f n z := by
  change c.comparison V n _ = _
  rw [comparison, Coinvariants.lift_mk]
  change ((c.difference V).f n).hom (_ : (chains V E).X n) = _
  exact ((c.difference V).f n).hom.map_smul a z

abbrev signInclusion := (c.signIso V).hom ≫ inclusion V p

private abbrev signSequence := ShortComplex.mk (c.signInclusion V) (projectChains V p)
  (by simp [signInclusion, inclusion])

private lemma signSequence_exact : (c.signSequence V).ShortExact := by
  apply ShortComplex.shortExact_of_iso _ (c.projection_shortExact V)
  refine ShortComplex.isoMk (c.signIso V).symm (Iso.refl _) (Iso.refl _) ?_ ?_
  · change (c.signIso V).inv ≫ (c.signIso V).hom ≫ inclusion V p = inclusion V p ≫ 𝟙 _
    simp
  · change 𝟙 _ ≫ projectChains V p = projectChains V p ≫ 𝟙 _; simp

/-- **Connecting homomorphism to sign homology.**
For a double cover $E\to X$, a commutative ring $R$ and an $R$-module $V$, the covering
projection gives a connecting map from $H_{n+1}(X;V)$ to the degree-$n$ homology of the
coinvariants of $C_*(E;V)\otimes_R R_{\rm sign}$. Its image maps to zero in $H_n(E;V)$
under the signed-difference inclusion.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.H, Example 3H.3, printed pp. 329–330, for the integral calculation
$R=V=\mathbb Z$. The statement with general $R$ and $V$ is derived here. -/
def connecting (n : ℕ) : (chains V X).homology (n + 1) ⟶ (c.signComplex V).homology n :=
  (c.signSequence_exact V).δ (n + 1) n rfl

/-- **The double-cover homology sequence with sign coefficients.**
Let $E\to X$ be a double cover, $R$ a commutative ring and $V$ an $R$-module. Write $S_*$
for the coinvariants of $C_*(E;V)\otimes_R R_{\rm sign}$ under simultaneous sheet exchange
and negation on the sign line. The sequence from $H_{n+1}(E;V)$ to $H_{n+1}(X;V)$ to
$H_n(S_*)$ to $H_n(E;V)$ to $H_n(X;V)$ is exact at the three interior groups. The outside
maps are induced by the covering projection; the map out of $H_n(S_*)$ takes signed differences.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.H, Example 3H.3, printed p. 330, for the integral calculation
$R=V=\mathbb Z$. The statement with general $R$ and $V$ is derived here. -/
theorem sign_homology_exact (n : ℕ) :
    Function.Exact (homologyMap (projectChains V p) (n + 1)) (c.connecting V n) ∧
    Function.Exact (c.connecting V n) (homologyMap (c.signInclusion V) n) ∧
    Function.Exact (homologyMap (c.signInclusion V) n) (homologyMap (projectChains V p) n) := by
  let h := c.signSequence_exact V
  exact ⟨(ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (h.homology_exact₃ ..),
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (h.homology_exact₁ ..),
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (h.homology_exact₂ n)⟩

/-- **Reading the connecting class from the boundary of a lift.**
For a double cover $E\to X$, fix an $R$-module $V$ over a commutative ring $R$. Lift a base
cycle of degree $n+1$ with coefficients in $V$ to any chain in $C_{n+1}(E;V)$. Its boundary
is the signed image of a unique degree-$n$ cycle in the coinvariants of
$C_*(E;V)\otimes_R R_{\rm sign}$. The connecting map takes the base class to the class of
this cycle, with unchanged boundary sign.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.H, Example 3H.3, printed p. 330, for the exact sequence with
$R=V=\mathbb Z$. The statement with general $R$ and $V$ is derived here. -/
theorem connecting_lift (n : ℕ) (z : (chains V X).cycles (n + 1)) (x : (chains V E).X (n + 1))
    (hx : (projectChains V p).f (n + 1) x = (chains V X).iCycles (n + 1) z) :
    ∃ w : (c.signComplex V).cycles n,
      ((c.signInclusion V).f n ((c.signComplex V).iCycles n w) = (chains V E).d (n + 1) n x ∧
        c.connecting V n ((chains V X).homologyπ (n + 1) z) = (c.signComplex V).homologyπ n w) ∧
      ∀ w' : (c.signComplex V).cycles n,
        (c.signInclusion V).f n ((c.signComplex V).iCycles n w') = (chains V E).d (n + 1) n x →
          w' = w := by
  let S := c.signSequence V
  have h := c.signSequence_exact V
  have hd := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp h n
  have hz : (projectChains V p).f n ((chains V E).d (n + 1) n x) = 0 := by
    rw [← HomologicalComplex.Hom.comm_apply, hx]; apply moduleCat_d_iCycles_apply
  obtain ⟨v,hv⟩ := (ShortComplex.moduleCat_exact_iff _).mp hd.exact _ hz
  let w := (c.signComplex V).moduleCatCyclesMk v _ rfl
    (h.d_eq_zero_of_f_eq_d_apply (n + 1) n x v hv _)
  have hw : (c.signComplex V).iCycles n w = v := iCycles_moduleCatCyclesMk ..
  have hw' : (c.signInclusion V).f n ((c.signComplex V).iCycles n w) = _ :=
    (congrArg ((c.signInclusion V).f n) hw).trans hv
  refine ⟨w, ⟨hw', h.moduleCat_δ_homologyπ _ _ rfl z x hx w hw'⟩, fun w' hw'₂ => ?_⟩
  exact (c.signComplex V).moduleCat_iCycles_injective n (hd.moduleCat_injective_f
    (hw'₂.trans hw'.symm))

/-- **Signed homology is upstairs homology between two vanishing base groups.**
Let $E\to X$ be a double cover and $V$ an $R$-module over a commutative ring $R$. If
$H_n(X;V)$ and $H_{n+1}(X;V)$ both vanish, the signed-difference inclusion identifies the
degree-$n$ homology of the coinvariants of $C_*(E;V)\otimes_R R_{\rm sign}$ with $H_n(E;V)$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.H, Example 3H.3, printed p. 330, for the manifold application with
$R=V=\mathbb Z$. The statement with general $R$ and $V$ is derived here. -/
theorem isIso_signInclusion (n : ℕ) (hprev : IsZero ((chains V X).homology (n + 1)))
    (hnext : IsZero ((chains V X).homology n)) : IsIso (homologyMap (c.signInclusion V) n) := by
  let h := c.signSequence_exact V
  have hm : Mono (homologyMap (c.signInclusion V) n) :=
    (_root_.CategoryTheory.ShortComplex.exact_iff_mono _ (hprev.eq_of_src _ _)).mp
      (h.homology_exact₁ (n + 1) n rfl)
  have he : Epi (homologyMap (c.signInclusion V) n) :=
    (ShortComplex.exact_iff_epi _ (hnext.eq_of_tgt _ _)).mp (h.homology_exact₂ n)
  exact isIso_of_mono_of_epi _

end DoubleCover.Exchange
