/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Decidability.HilbertTenthOverRing

/-!
# Hilbert's tenth problem over a ring of algebraic numbers does not depend on the presentation

For two computable presentations of the algebraic closure of `ℚ` with mutual computable
conversions, Hilbert's tenth problem over any subring is decidable for one presentation
exactly when it is decidable for the other
(`Cslib.HilbertTenthOverRingWanted.hilbertTenthDecidableAlgebraic_congr`).

Source: B. Poonen, *Using elliptic curves of rank one towards the undecidability of Hilbert's
tenth problem over rings of algebraic integers*, ANTS-V, LNCS 2369, Springer, 2002, pp. 33–42,
introduction (arXiv:math/0204001); J. Koenigsmann, *Undecidability in number theory*, in Model
Theory in Algebra, Analysis and Arithmetic, LNM 2111, Springer, 2014, pp. 159–195, §§3, 5
(arXiv:1309.0441).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.HilbertTenthOverRingWanted

open Cslib.Decidability.HilbertTenth

private theorem computablePred_and {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) :
    ComputablePred fun a => p a ∧ q a := by
  obtain ⟨f, hf, rfl⟩ := ComputablePred.computable_iff.mp hp
  obtain ⟨g, hg, rfl⟩ := ComputablePred.computable_iff.mp hq
  refine ComputablePred.computable_iff.mpr ⟨fun a => f a && g a, ?_, ?_⟩
  · exact Primrec.and.to_comp.comp hf hg
  · funext a
    simp [Bool.and_eq_true]
private theorem computablePred_comp {α β : Type*} [Primcodable α] [Primcodable β]
    {p : β → Prop} {f : α → β} (hp : ComputablePred p) (hf : Computable f) :
    ComputablePred fun a => p (f a) := by
  obtain ⟨g, hg, rfl⟩ := ComputablePred.computable_iff.mp hp
  refine ComputablePred.computable_iff.mpr ⟨fun a => g (f a), hg.comp hf, rfl⟩
private theorem primrec_evaln_fixed (c : Nat.Partrec.Code) :
    Primrec₂ fun t n => Nat.Partrec.Code.evaln t c n := by
  refine Primrec₂.mk ((Nat.Partrec.Code.primrec_evaln.comp
    ((Primrec.fst.pair (Primrec.const c)).pair Primrec.snd)).of_eq fun p => rfl)
private theorem primrecRel_conv (c : Nat.Partrec.Code) :
    PrimrecRel fun (term : List ℕ × ℕ) (t : ℕ) =>
      ∃ d, Nat.Partrec.Code.evaln t c term.2 = some d := by
  have hIsSome : Primrec fun p : (List ℕ × ℕ) × ℕ =>
      (Nat.Partrec.Code.evaln p.2 c p.1.2).isSome :=
    (Primrec.option_isSome.comp₂ (primrec_evaln_fixed c)).comp Primrec.snd
      (Primrec.snd.comp Primrec.fst)
  have hPred : PrimrecPred fun p : (List ℕ × ℕ) × ℕ =>
      (Nat.Partrec.Code.evaln p.2 c p.1.2).isSome = true := by
    refine ⟨fun p => inferInstance, hIsSome.of_eq fun p => ?_⟩
    cases h : (Nat.Partrec.Code.evaln p.2 c p.1.2).isSome <;> simp [h]
  refine PrimrecPred.of_eq hPred fun p => ?_
  cases h : Nat.Partrec.Code.evaln p.2 c p.1.2 with
  | none => simp [h]
  | some d => simp [h]
private theorem primrecPred_allConv (c : Nat.Partrec.Code) :
    PrimrecPred fun p : H10Input × ℕ =>
      ∀ term ∈ p.1.2, ∃ d, Nat.Partrec.Code.evaln p.2 c term.2 = some d :=
  PrimrecRel.comp (PrimrecRel.forall_mem_list (primrecRel_conv c))
    (Primrec.snd.comp Primrec.fst) Primrec.snd
private def convTerm (c : Nat.Partrec.Code) (p : H10Input × ℕ) (term : List ℕ × ℕ) :
    List ℕ × ℕ :=
  (term.1, (Nat.Partrec.Code.evaln p.2 c term.2).getD 0)
private theorem primrec_convTerm (c : Nat.Partrec.Code) :
    Primrec₂ (convTerm c) := by
  unfold convTerm
  refine Primrec₂.mk (Primrec.pair ?_ ?_)
  · exact Primrec.fst.comp Primrec.snd
  · refine Primrec₂.comp Primrec.option_getD ?_ (Primrec.const 0)
    refine Primrec₂.comp (primrec_evaln_fixed c) ?_ ?_
    · exact Primrec.snd.comp Primrec.fst
    · exact Primrec.snd.comp Primrec.snd
private def convInput (c : Nat.Partrec.Code) (p : H10Input × ℕ) : H10Input :=
  (p.1.1, p.1.2.map fun term => convTerm c p term)
private theorem primrec_convInput (c : Nat.Partrec.Code) : Primrec (convInput c) := by
  unfold convInput
  refine Primrec.pair (Primrec.fst.comp Primrec.fst) ?_
  refine Primrec.list_map (Primrec.snd.comp Primrec.fst) (primrec_convTerm c)
private def t1Of (q : H10Input × ℕ × Bool) : ℕ := (Nat.unpair q.2.1).1
private theorem primrec_t1Of : Primrec t1Of := by
  unfold t1Of
  exact Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.snd))
private def t2Of (q : H10Input × ℕ × Bool) : ℕ := (Nat.unpair q.2.1).2
private theorem primrec_t2Of : Primrec t2Of := by
  unfold t2Of
  exact Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.snd))
private def convArg (q : H10Input × ℕ × Bool) : H10Input × ℕ := (q.1, t1Of q)
private theorem primrec_convArg : Primrec convArg := by
  unfold convArg
  exact Primrec.pair Primrec.fst primrec_t1Of
private theorem primrecPred_allConv_q (c : Nat.Partrec.Code) :
    PrimrecPred fun q : H10Input × ℕ × Bool =>
      ∀ term ∈ q.1.2, ∃ d, Nat.Partrec.Code.evaln (t1Of q) c term.2 = some d :=
  (primrecPred_allConv c).comp primrec_convArg
private def v1Arg (c : Nat.Partrec.Code) (q : H10Input × ℕ × Bool) :
    H10Input × ℕ × Bool :=
  (convInput c (convArg q), t2Of q, q.2.2)
private theorem computable_v1Arg (c : Nat.Partrec.Code) : Computable (v1Arg c) := by
  unfold v1Arg convArg t1Of t2Of
  refine Computable.pair ?_ (Computable.pair ?_ ?_)
  · refine (primrec_convInput c).to_comp.comp ?_
    exact Computable.pair Computable.fst
      (Computable.fst.comp (Computable.unpair.comp (Computable.fst.comp Computable.snd)))
  · exact Computable.snd.comp (Computable.unpair.comp (Computable.fst.comp Computable.snd))
  · exact Computable.snd.comp Computable.snd
private theorem conv_correct {R : Type*} [CommRing R] {A : Subring R}
    {E1 E2 : Coding ↥A} {g : ℕ →. ℕ}
    (hgSpec : ∀ c a, E2.val c = some a → ∃ d ∈ g c, E1.val d = some a)
    {cd : Nat.Partrec.Code} (hc_eval : cd.eval = g)
    {c_oeff d' t1 : ℕ} {a : ↥A}
    (hE2 : E2.val c_oeff = some a) (hEvaln : Nat.Partrec.Code.evaln t1 cd c_oeff = some d') :
    E1.val d' = some a := by
  have hmem_opt : d' ∈ Nat.Partrec.Code.evaln t1 cd c_oeff := Option.mem_def.mpr hEvaln
  have hmem_part : d' ∈ cd.eval c_oeff := Nat.Partrec.Code.evaln_sound hmem_opt
  have hmem_g : d' ∈ g c_oeff := hc_eval ▸ hmem_part
  obtain ⟨d, hd_mem, hd_val⟩ := hgSpec c_oeff a hE2
  have heq : d = d' := Part.mem_unique hd_mem hmem_g
  exact heq ▸ hd_val
private theorem exists_conv_bound_single {R : Type*} [CommRing R] {A : Subring R}
    {E1 E2 : Coding ↥A} {g : ℕ →. ℕ}
    (hgSpec : ∀ c a, E2.val c = some a → ∃ d ∈ g c, E1.val d = some a)
    {cd : Nat.Partrec.Code} (hc_eval : cd.eval = g) (c_oeff : ℕ) :
    ∃ k, ∀ a, E2.val c_oeff = some a →
      ∃ d, Nat.Partrec.Code.evaln k cd c_oeff = some d ∧ E1.val d = some a := by
  cases hval : E2.val c_oeff with
  | none =>
    refine ⟨0, fun a ha => absurd ha ?_⟩
    simp
  | some a0 =>
    obtain ⟨d, hd_mem, hd_val⟩ := hgSpec c_oeff a0 hval
    have hd_eval : d ∈ cd.eval c_oeff := hc_eval ▸ hd_mem
    obtain ⟨k, hk_mem⟩ := Nat.Partrec.Code.evaln_complete.mp hd_eval
    refine ⟨k, fun a ha => ?_⟩
    have ha0 : a0 = a := Option.some.inj ha
    refine ⟨d, Option.mem_def.mp hk_mem, ha0 ▸ hd_val⟩
private theorem exists_conv_bound_list {R : Type*} [CommRing R] {A : Subring R}
    {E1 E2 : Coding ↥A} {g : ℕ →. ℕ}
    (hgSpec : ∀ c a, E2.val c = some a → ∃ d ∈ g c, E1.val d = some a)
    {cd : Nat.Partrec.Code} (hc_eval : cd.eval = g) (L : List (List ℕ × ℕ)) :
    ∃ K, ∀ term ∈ L, ∀ a, E2.val term.2 = some a →
      ∃ d, Nat.Partrec.Code.evaln K cd term.2 = some d ∧ E1.val d = some a := by
  induction L with
  | nil => exact ⟨0, fun term hmem => absurd hmem (by simp)⟩
  | cons hd tl ih =>
    obtain ⟨K_tail, h_tail⟩ := ih
    obtain ⟨k_head, h_head⟩ := exists_conv_bound_single hgSpec hc_eval hd.2
    refine ⟨max k_head K_tail, fun term hmem a ha => ?_⟩
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | hmem_tail
    · obtain ⟨d, hd_evaln, hd_val⟩ := h_head a ha
      have hmem : d ∈ Nat.Partrec.Code.evaln k_head cd term.2 :=
        Option.mem_def.mpr hd_evaln
      have hmono := Nat.Partrec.Code.evaln_mono (Nat.le_max_left k_head K_tail) hmem
      exact ⟨d, Option.mem_def.mp hmono, hd_val⟩
    · obtain ⟨d, hd_evaln, hd_val⟩ := h_tail term hmem_tail a ha
      have hmem : d ∈ Nat.Partrec.Code.evaln K_tail cd term.2 :=
        Option.mem_def.mpr hd_evaln
      have hmono := Nat.Partrec.Code.evaln_mono (Nat.le_max_right k_head K_tail) hmem
      exact ⟨d, Option.mem_def.mp hmono, hd_val⟩
private theorem isInstance_conv {R : Type*} [CommRing R] {A : Subring R}
    {E1 E2 : Coding ↥A} {cd : Nat.Partrec.Code} {I2 : H10Input} {t1 : ℕ}
    (hInst : H10Input.IsInstance A E2 I2)
    (hConv : ∀ term ∈ I2.2, ∀ a, E2.val term.2 = some a →
      ∃ d, Nat.Partrec.Code.evaln t1 cd term.2 = some d ∧ E1.val d = some a) :
    H10Input.IsInstance A E1 (convInput cd (I2, t1)) := by
  unfold convInput convTerm at *
  simp only at *
  constructor
  · exact hInst.1
  · intro tprime hmem
    rw [List.mem_map] at hmem
    obtain ⟨term, hterm_mem, rfl⟩ := hmem
    obtain ⟨hlen, a0, ha0⟩ := hInst.2 term hterm_mem
    obtain ⟨d, hd_evaln, hd_val⟩ := hConv term hterm_mem a0 ha0
    refine ⟨?_, a0, ?_⟩
    · simpa using hlen
    · simpa [hd_evaln] using hd_val
private theorem poly_conv {R : Type*} [CommRing R] {A : Subring R}
    {E1 E2 : Coding ↥A} {cd : Nat.Partrec.Code} {I2 : H10Input} {t1 : ℕ}
    (hInst : H10Input.IsInstance A E2 I2)
    (hConv : ∀ term ∈ I2.2, ∀ a, E2.val term.2 = some a →
      ∃ d, Nat.Partrec.Code.evaln t1 cd term.2 = some d ∧ E1.val d = some a) :
    H10Input.poly A E1 (convInput cd (I2, t1)) = H10Input.poly A E2 I2 := by
  unfold H10Input.poly convInput convTerm
  simp only
  rw [List.map_map]
  refine congrArg List.sum (List.map_congr_left fun term hterm_mem => ?_)
  obtain ⟨-, a0, ha0⟩ := hInst.2 term hterm_mem
  obtain ⟨d, hd_evaln, hd_val⟩ := hConv term hterm_mem a0 ha0
  have hget1 : (Nat.Partrec.Code.evaln t1 cd term.2).getD 0 = d := by simp [hd_evaln]
  have hcoeff1 : ((E1.val ((Nat.Partrec.Code.evaln t1 cd term.2).getD 0)).getD 0) = a0 := by
    simp [hget1, hd_val]
  have hcoeff2 : ((E2.val term.2).getD 0) = a0 := by simp [ha0]
  simp [hcoeff1, hcoeff2]
private theorem isYes_conv {R : Type*} [CommRing R] {A : Subring R}
    {E1 E2 : Coding ↥A} {cd : Nat.Partrec.Code} {I2 : H10Input} {t1 : ℕ}
    (hInst : H10Input.IsInstance A E2 I2)
    (hConv : ∀ term ∈ I2.2, ∀ a, E2.val term.2 = some a →
      ∃ d, Nat.Partrec.Code.evaln t1 cd term.2 = some d ∧ E1.val d = some a) :
    H10Input.IsYes A E1 (convInput cd (I2, t1)) ↔ H10Input.IsYes A E2 I2 := by
  have hpoly := poly_conv hInst hConv
  unfold H10Input.IsYes
  rw [hpoly]
  exact Iff.rfl
private theorem transfer_of_convertsTo {R : Type*} [CommRing R] {A : Subring R}
    {E1 E2 : Coding ↥A} (hConv : E2.ConvertsTo E1)
    (hDec1 : HilbertTenthDecidable A E1) : HilbertTenthDecidable A E2 := by
  obtain ⟨g, hgPartrec, hgSpec⟩ := hConv
  obtain ⟨cd, hc_eval⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hgPartrec)
  obtain ⟨V1, hV1dec, hV1spec⟩ := hDec1
  have hV1comp : ComputablePred V1 :=
    Cslib.Decidability.tm2Decidable_iff_computablePred.mp hV1dec
  let V2 : H10Input × ℕ × Bool → Prop := fun q =>
    (∀ term ∈ q.1.2, ∃ d, Nat.Partrec.Code.evaln (t1Of q) cd term.2 = some d) ∧
      V1 (v1Arg cd q)
  have hV2comp : ComputablePred V2 := by
    unfold V2
    refine computablePred_and ?_ (computablePred_comp hV1comp (computable_v1Arg cd))
    exact PrimrecPred.computablePred (primrecPred_allConv_q cd)
  have hV2dec : Cslib.Decidability.TM2Decidable V2 :=
    Cslib.Decidability.tm2Decidable_iff_computablePred.mpr hV2comp
  refine ⟨V2, hV2dec, fun I2 hInst2 => ?_⟩
  constructor
  · obtain ⟨K, hKspec⟩ := exists_conv_bound_list hgSpec hc_eval I2.2
    have hInst1 : H10Input.IsInstance A E1 (convInput cd (I2, K)) :=
      isInstance_conv hInst2 hKspec
    obtain ⟨⟨t2, b, hV1mem⟩, -⟩ := hV1spec (convInput cd (I2, K)) hInst1
    refine ⟨Nat.pair K t2, b, ?_⟩
    have hunpair : Nat.unpair (Nat.pair K t2) = (K, t2) := Nat.unpair_pair K t2
    have ht1 : t1Of (I2, Nat.pair K t2, b) = K := by
      unfold t1Of
      simp [hunpair]
    have hvarg : v1Arg cd (I2, Nat.pair K t2, b) = (convInput cd (I2, K), t2, b) := by
      unfold v1Arg convArg t1Of t2Of
      simp [hunpair]
    unfold V2
    simp only [ht1, hvarg]
    constructor
    · intro term hterm_mem
      obtain ⟨a0, ha0⟩ := (hInst2.2 term hterm_mem).2
      obtain ⟨d, hd_evaln, -⟩ := hKspec term hterm_mem a0 ha0
      exact ⟨d, hd_evaln⟩
    · simpa [hvarg] using hV1mem
  · intro t b hV2mem
    unfold V2 v1Arg convArg t1Of t2Of at hV2mem
    simp only at hV2mem
    obtain ⟨hAllConv, hV1mem⟩ := hV2mem
    have hConv : ∀ term ∈ I2.2, ∀ a, E2.val term.2 = some a →
        ∃ d, Nat.Partrec.Code.evaln (Nat.unpair t).1 cd term.2 = some d ∧
          E1.val d = some a := by
      intro term hterm_mem a ha
      obtain ⟨d', hd'_evaln⟩ := hAllConv term hterm_mem
      exact ⟨d', hd'_evaln, conv_correct hgSpec hc_eval ha hd'_evaln⟩
    have hInst1 : H10Input.IsInstance A E1 (convInput cd (I2, (Nat.unpair t).1)) :=
      isInstance_conv hInst2 hConv
    have hIsYes : H10Input.IsYes A E1 (convInput cd (I2, (Nat.unpair t).1)) ↔
        H10Input.IsYes A E2 I2 :=
      isYes_conv hInst2 hConv
    have hV1corr := (hV1spec (convInput cd (I2, (Nat.unpair t).1)) hInst1).2
      (Nat.unpair t).2 b hV1mem
    exact hV1corr.trans hIsYes
private theorem convertsTo_restrict {K : Type*} [CommRing K] {E1 E2 : Coding K}
    (h : E1.ConvertsTo E2) (T : Subring K) :
    (E1.restrict T).ConvertsTo (E2.restrict T) := by
  obtain ⟨g, hgPartrec, hgSpec⟩ := h
  refine ⟨g, hgPartrec, fun c a ha => ?_⟩
  have hE1 : E1.val c = some (a : K) := Coding.restrictVal_eq_some.mp ha
  obtain ⟨d, hd_mem, hd_val⟩ := hgSpec c (a : K) hE1
  exact ⟨d, hd_mem, Coding.restrictVal_eq_some.mpr hd_val⟩

/-- **Hilbert's tenth problem over a ring of algebraic numbers does not depend on the
presentation.** If two computable presentations $P_1$ and $P_2$ of the algebraic closure
$\overline{\mathbb{Q}}$ of $\mathbb{Q}$ can each be converted into the other by a Turing machine,
then for every subring $S \subseteq \overline{\mathbb{Q}}$, Hilbert's tenth problem over $S$ with
coefficients given as algebraic numbers (`HilbertTenthDecidableAlgebraic`) is decidable for $P_1$
exactly when it is decidable for $P_2$.

Source: B. Poonen, *Using elliptic curves of rank one towards the undecidability of Hilbert's
tenth problem over rings of algebraic integers*, ANTS-V, LNCS 2369, Springer, 2002, pp. 33–42,
introduction (arXiv:math/0204001); J. Koenigsmann, *Undecidability in number theory*, in Model
Theory in Algebra, Analysis and Arithmetic, LNM 2111, Springer, 2014, pp. 159–195, §§3, 5
(arXiv:1309.0441). -/
public theorem hilbertTenthDecidableAlgebraic_congr
    {P₁ P₂ : ComputablePresentation (AlgebraicClosure ℚ)}
    (h₁₂ : P₁.toCoding.ConvertsTo P₂.toCoding) (h₂₁ : P₂.toCoding.ConvertsTo P₁.toCoding)
    (S : Subring (AlgebraicClosure ℚ)) :
    HilbertTenthDecidableAlgebraic P₁ S ↔ HilbertTenthDecidableAlgebraic P₂ S := by
  unfold HilbertTenthDecidableAlgebraic
  constructor
  · intro hDec1
    exact transfer_of_convertsTo
      (convertsTo_restrict (convertsTo_restrict h₂₁ S) ⊤) hDec1
  · intro hDec2
    exact transfer_of_convertsTo
      (convertsTo_restrict (convertsTo_restrict h₁₂ S) ⊤) hDec2

end Cslib.HilbertTenthOverRingWanted
