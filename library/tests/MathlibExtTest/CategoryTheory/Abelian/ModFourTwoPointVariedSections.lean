/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ShortExactSectionDifference
public import MathlibExtTest.CategoryTheory.Abelian.ModFourTwoPointPostFunctorReadouts
public import Mathlib.CategoryTheory.Discrete.Basic
public import Mathlib.CategoryTheory.Products.Basic

/-!
# Actual nonconstant sections and two native return choices

The original split rank-two module sequence has a genuine section of its
two-point constant image whose components differ by the original inclusion.
This section is noninvertible and is outside the image of the constant functor.
The two native const-comp-evaluation returns yield different original sections,
whose difference has the proved original inclusion primitive.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

namespace MathlibExtTest.ModFourTwoPointVariedSections

open MathlibExtTest.ModFourAllPositiveExt
open MathlibExtTest.ModFourTwoPointPostFunctorReadouts

/-- **The original rank-two split module sequence is the native biproduct sequence.**
Fix $R=\mathbb Z/4$, free $P=R$ in $C=\operatorname{ModuleCat}^{0}(R)$,
and native biproduct $B=P\oplus P$. Let $S=(P\to^{\iota_1}B\to^{\pi_2}P)$;
the native biproduct identities give its actual zero composite.

Source: derived here. -/
def splitSequence : ShortComplex C :=
  ShortComplex.mk (biprod.inl : P ⟶ P ⊞ P) (biprod.snd : P ⊞ P ⟶ P) (by simp)

/-- **The original native biproduct sequence is actually short exact.**
For $R=\mathbb Z/4$, free $P=R$, $B=P\oplus P$ and
$S=(P\to^{\iota_1}B\to^{\pi_2}P)$, native $pi_1$ and $iota_2$ form
a splitting: $\iota_1;\pi_1=\iota_2;\pi_2=\mathrm{id}_P$ and
$\pi_1;\iota_1+\pi_2;\iota_2=\mathrm{id}_B$.
The existing native splitting theorem earns short exactness.

Source: derived here. -/
lemma splitSequence_shortExact : splitSequence.ShortExact := by
  let h : splitSequence.Splitting :=
    { r := biprod.fst
      s := biprod.inr
      f_r := by simp [splitSequence]
      s_g := by simp [splitSequence]
      id := biprod.total }
  exact h.shortExact

/-- **The actual two-point section has distinct native components.**
Fix $R=\mathbb Z/4$, free $P=R$, $B=P\oplus P$ and the actual two-point
constant coefficient $F:C\to(\mathrm{Discrete}(\mathrm{Bool})\to C)$.
The native transformation $t:F(P)\to F(B)$ has
$t_{\mathrm{false}}=\iota_2$ and $t_{\mathrm{true}}=\iota_2+\iota_1$.
The existing discrete natural-transformation constructor supplies naturality.

Source: derived here. -/
def variedSection : twoPointPostFunctor.obj P ⟶ twoPointPostFunctor.obj (P ⊞ P) :=
  Discrete.natTrans (fun b => match b.as with
    | false => biprod.inr
    | true => biprod.inr + biprod.inl)

/-- **The actual varied transformation is a section of the original mapped projection.**
For $R=\mathbb Z/4$, free $P=R$, $B=P\oplus P$, actual two-point $F$ and
$t_{\mathrm{false}}=\iota_2$, $t_{\mathrm{true}}=\iota_2+\iota_1$,
one has $t;F(\pi_2)=\mathrm{id}_{F(P)}$.
Both component identities use native biproduct composition; no expected section is assumed.

Source: derived here. -/
lemma variedSection_projection :
    variedSection ≫ twoPointPostFunctor.map (biprod.snd : P ⊞ P ⟶ P) =
      𝟙 (twoPointPostFunctor.obj P) := by
  apply NatTrans.ext
  funext b
  rcases b with ⟨b⟩
  cases b
  · change (biprod.inr : P ⟶ P ⊞ P) ≫ biprod.snd = 𝟙 P
    exact biprod.inr_snd
  · change (biprod.inr + biprod.inl : P ⟶ P ⊞ P) ≫ biprod.snd = 𝟙 P
    rw [add_comp, biprod.inr_snd, biprod.inl_snd, add_zero]

private lemma identity_P_ne_zero : (𝟙 P : P ⟶ P) ≠ 0 := by
  intro h
  have h1 := congrArg (fun f : P ⟶ P => f (1 : R)) h
  exact (by decide : (1 : R) ≠ 0) h1

/-- **The actual varied section lies outside the constant coefficient image.**
For $R=\mathbb Z/4$, free $P=R$, $B=P\oplus P$, actual two-point $F$ and
$t_{\mathrm{false}}=\iota_2$, $t_{\mathrm{true}}=\iota_2+\iota_1$,
there is no original $s:P\to B$ with $F(s)=t$.
The two components would make $\iota_1=0$, forcing the nonzero free identity
$\iota_1;\pi_1=\mathrm{id}_P$ to vanish. No fullness premise is used.

Source: derived here. -/
lemma variedSection_not_in_original_image :
    ¬ ∃ s : P ⟶ P ⊞ P, twoPointPostFunctor.map s = variedSection := by
  rintro ⟨s, hs⟩
  have hf := congrArg (fun t => t.app (Discrete.mk false)) hs
  have ht := congrArg (fun t => t.app (Discrete.mk true)) hs
  change s = (biprod.inr : P ⟶ P ⊞ P) at hf
  change s = (biprod.inr + biprod.inl : P ⟶ P ⊞ P) at ht
  rw [hf] at ht
  have hz : (biprod.inl : P ⟶ P ⊞ P) = 0 := by
    apply Eq.symm
    apply add_left_cancel (a := (biprod.inr : P ⟶ P ⊞ P))
    simpa only [add_zero] using ht
  have h := congrArg (fun f : P ⟶ P ⊞ P => f ≫ (biprod.fst : P ⊞ P ⟶ P)) hz
  exact identity_P_ne_zero (by simpa only [biprod.inl_fst, zero_comp] using h)

/-- **The actual varied coefficient section is noninvertible.**
For $R=\mathbb Z/4$, free $P=R$, $B=P\oplus P$ and actual two-point $F$,
the transformation with components $\iota_2$ and $\iota_2+\iota_1$ is not an isomorphism.
An invertible false component would make $\iota_2$ epic; its zero composite with
$\pi_1$ would force $\pi_1=0$ and hence the original free identity to vanish.

Source: derived here. -/
lemma variedSection_not_isIso : ¬ IsIso variedSection := by
  intro h
  letI := h
  haveI : IsIso (biprod.inr : P ⟶ P ⊞ P) := by
    change IsIso (variedSection.app (Discrete.mk false))
    infer_instance
  have hz : (biprod.fst : P ⊞ P ⟶ P) = 0 := by
    apply (cancel_epi (biprod.inr : P ⟶ P ⊞ P)).1
    rw [biprod.inr_fst, comp_zero]
  have h := congrArg (fun f : P ⊞ P ⟶ P => (biprod.inl : P ⟶ P ⊞ P) ≫ f) hz
  exact identity_P_ne_zero (by simpa only [biprod.inl_fst, comp_zero] using h)

/-- **The native false-point return reads the original unshifted section.**
For $R=\mathbb Z/4$, free $P=R$, $B=P\oplus P$, actual two-point $F$ and
varied $t$, let $e_{\mathrm{false}}:F\operatorname{ev}_{\mathrm{false}}\cong\mathrm{Id}$
be the existing native const-comp-evaluation isomorphism.
Its actual return reads $e_{\mathrm{false}}^{-1};\operatorname{ev}_{\mathrm{false}}(t);
e_{\mathrm{false}}=\iota_2$.

Source: derived here. -/
lemma native_false_return :
    (Functor.constCompEvaluationObj C (Discrete.mk false)).inv.app P ≫
      ((evaluation (Discrete Bool) C).obj (Discrete.mk false)).map variedSection ≫
        (Functor.constCompEvaluationObj C (Discrete.mk false)).hom.app (P ⊞ P) =
      (biprod.inr : P ⟶ P ⊞ P) := by
  change 𝟙 P ≫ (biprod.inr : P ⟶ P ⊞ P) ≫ 𝟙 (P ⊞ P) = biprod.inr
  rw [Category.id_comp, Category.comp_id]

/-- **The native true-point return reads the original translated section.**
For $R=\mathbb Z/4$, free $P=R$, $B=P\oplus P$, actual two-point $F$ and
varied $t$, the existing native const-comp-evaluation isomorphism at true gives
$e_{\mathrm{true}}^{-1};\operatorname{ev}_{\mathrm{true}}(t);e_{\mathrm{true}}
=\iota_2+\iota_1$. Thus actual return choices can yield different sections,
while their original inclusion primitive remains determined by native exactness.

Source: derived here. -/
lemma native_true_return :
    (Functor.constCompEvaluationObj C (Discrete.mk true)).inv.app P ≫
      ((evaluation (Discrete Bool) C).obj (Discrete.mk true)).map variedSection ≫
        (Functor.constCompEvaluationObj C (Discrete.mk true)).hom.app (P ⊞ P) =
      (biprod.inr + biprod.inl : P ⟶ P ⊞ P) := by
  change 𝟙 P ≫ (biprod.inr + biprod.inl : P ⟶ P ⊞ P) ≫ 𝟙 (P ⊞ P) =
    biprod.inr + biprod.inl
  rw [Category.id_comp, Category.comp_id]

/-- **The two native return sections have the explicit nonzero original inclusion primitive.**
For $R=\mathbb Z/4$, free $P=R$, $B=P\oplus P$, original
$S=(P\to^{\iota_1}B\to^{\pi_2}P)$ and varied two-point section $t$,
the false and true native returns are $\iota_2$ and $\iota_2+\iota_1$.
There exists a unique $a:P\to P$ with $a;\iota_1=\iota_2-(\iota_2+\iota_1)$,
and it is $a=-\mathrm{id}_P$. This gives the exact choice difference, without
identifying the return sections or assuming a desired primitive.

Source: derived here. -/
lemma native_return_difference_primitive :
    ∃! a : P ⟶ P, a ≫ (biprod.inl : P ⟶ P ⊞ P) =
      biprod.inr - (biprod.inr + biprod.inl) := by
  refine ⟨-𝟙 P, ?_, ?_⟩
  · simp only [neg_comp, Category.id_comp, sub_add_eq_sub_sub, sub_self, zero_sub]
  · intro a ha
    apply (cancel_mono (biprod.inl : P ⟶ P ⊞ P)).1
    simpa only [neg_comp, Category.id_comp, sub_add_eq_sub_sub, sub_self, zero_sub] using ha

/-- **The two actual native return sections have the original signed difference formula.**
For $R=\mathbb Z/4$, free $P=R$, $B=P\oplus P$ and varied two-point section
$t$, the native return sections are $\iota_2$ and $\iota_2+\iota_1$.
Their actual difference is $\iota_2-(\iota_2+\iota_1)=(-\mathrm{id}_P);\iota_1$.
The sign comes from the original order of the two return choices.

Source: derived here. -/
lemma native_return_difference_formula :
    (biprod.inr - (biprod.inr + biprod.inl) : P ⟶ P ⊞ P) =
      (-𝟙 P) ≫ (biprod.inl : P ⟶ P ⊞ P) := by
  simp only [neg_comp, Category.id_comp, sub_add_eq_sub_sub, sub_self, zero_sub]

/-- **The original signed return primitive is nonzero and differs from the positive identity.**
For $R=\mathbb Z/4$, free $P=R$ and the actual two-point return difference,
$-\mathrm{id}_P\ne0$ and $-\mathrm{id}_P\ne\mathrm{id}_P$.
Evaluation at the original $1\in R$ reads $-1=3$, which differs from both
$0$ and $1$. This distinguishes the sign on the original order-four module.

Source: derived here. -/
lemma signed_return_primitive_nonzero_distinct :
    (-𝟙 P : P ⟶ P) ≠ 0 ∧ (-𝟙 P : P ⟶ P) ≠ 𝟙 P := by
  constructor
  · intro h
    have h1 := congrArg (fun f : P ⟶ P => f (1 : R)) h
    change (-1 : R) = 0 at h1
    exact (by decide : (-1 : R) ≠ 0) h1
  · intro h
    have h1 := congrArg (fun f : P ⟶ P => f (1 : R)) h
    change (-1 : R) = 1 at h1
    exact (by decide : (-1 : R) ≠ 1) h1

end MathlibExtTest.ModFourTwoPointVariedSections
