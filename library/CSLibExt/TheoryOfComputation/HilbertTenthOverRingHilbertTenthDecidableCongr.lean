/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Decidability.HilbertTenthOverRing
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.RE

/-!
# Hilbert's tenth problem over a ring does not depend on the coding

Transfer of decidability across mutually convertible codings via step-bounded
translation of coefficient codes.

Source: B. Poonen, *Using elliptic curves of rank one towards the undecidability of Hilbert's
tenth problem over rings of algebraic integers*, ANTS-V, LNCS 2369, Springer, 2002, pp. 33–42,
introduction (arXiv:math/0204001); K. Eisenträger and A. Shlapentokh, *Hilbert's tenth problem
over function fields of positive characteristic not containing the algebraic closure of a finite
field*, J. Eur. Math. Soc. 19 (2017), 2103–2138, introduction (arXiv:1306.2669); J. Koenigsmann,
*Undecidability in number theory*, in Model Theory in Algebra, Analysis and Arithmetic, LNM 2111,
Springer, 2014, pp. 159–195, §§3, 5 (arXiv:1309.0441).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.HilbertTenthOverRingWanted

open Cslib.Decidability.HilbertTenth

private theorem transfer {R : Type*} [CommRing R] (A : Subring R)
    {E₁ E₂ : Coding A} (h₁₂ : E₁.ConvertsTo E₂) :
    HilbertTenthDecidable A E₂ → HilbertTenthDecidable A E₁ := by
  rintro ⟨V₂, hV₂dec, hV₂tc⟩
  obtain ⟨g, hgpart, hgspec⟩ := h₁₂
  obtain ⟨c0, hc0⟩ :=
    Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hgpart)
  have hV₂pred : ComputablePred V₂ :=
    Cslib.Decidability.tm2Decidable_iff_computablePred.mp hV₂dec
  obtain ⟨chi2, hchi2comp, rfl⟩ := ComputablePred.computable_iff.mp hV₂pred
  have ht : Primrec (fun p : H10Input × ℕ × Bool => p.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hunpair : Primrec (fun p : H10Input × ℕ × Bool => Nat.unpair p.2.1) :=
    Primrec.unpair.comp ht
  have hkk : Primrec (fun p : H10Input × ℕ × Bool => (Nat.unpair p.2.1).1) :=
    Primrec.fst.comp hunpair
  have ht2 : Primrec (fun p : H10Input × ℕ × Bool => (Nat.unpair p.2.1).2) :=
    Primrec.snd.comp hunpair
  have hf : Primrec (fun p : H10Input × ℕ × Bool => p.1.2) :=
    Primrec.snd.comp Primrec.fst
  have heval :
      Primrec (fun q : (H10Input × ℕ × Bool) × (List ℕ × ℕ) =>
        Nat.Partrec.Code.evaln (Nat.unpair q.1.2.1).1 c0 q.2.2) := by
    have hkk1 :
        Primrec (fun q : (H10Input × ℕ × Bool) × (List ℕ × ℕ) =>
          (Nat.unpair q.1.2.1).1) := hkk.comp Primrec.fst
    have hc :
        Primrec
          (fun q : (H10Input × ℕ × Bool) × (List ℕ × ℕ) => q.2.2) :=
      Primrec.snd.comp Primrec.snd
    have hphi :
        Primrec (fun q : (H10Input × ℕ × Bool) × (List ℕ × ℕ) =>
          (((Nat.unpair q.1.2.1).1, c0), q.2.2)) :=
      Primrec.pair (Primrec.pair hkk1 (Primrec.const c0)) hc
    have h := Nat.Partrec.Code.primrec_evaln.comp hphi
    simpa using h
  have hg :
      Primrec₂ (fun (p : H10Input × ℕ × Bool) (t : List ℕ × ℕ) =>
        (t.1, (Nat.Partrec.Code.evaln (Nat.unpair p.2.1).1 c0 t.2).getD 0)) := by
    have hget :
        Primrec (fun q : (H10Input × ℕ × Bool) × (List ℕ × ℕ) =>
          (Nat.Partrec.Code.evaln (Nat.unpair q.1.2.1).1 c0 q.2.2).getD 0) :=
      Primrec₂.comp Primrec.option_getD heval (Primrec.const 0)
    have hfst :
        Primrec
          (fun q : (H10Input × ℕ × Bool) × (List ℕ × ℕ) => q.2.1) :=
      Primrec.fst.comp Primrec.snd
    exact Primrec.pair hfst hget
  have hp :
      Primrec₂ (fun (p : H10Input × ℕ × Bool) (t : List ℕ × ℕ) =>
        (Nat.Partrec.Code.evaln (Nat.unpair p.2.1).1 c0 t.2).isSome) :=
    Primrec.option_isSome.comp heval
  have hL2 :
      Primrec (fun p : H10Input × ℕ × Bool =>
        p.1.2.map fun t =>
          (t.1, (Nat.Partrec.Code.evaln (Nat.unpair p.2.1).1 c0 t.2).getD 0)) :=
    Primrec.list_map hf hg
  have hok :
      Primrec (fun p : H10Input × ℕ × Bool =>
        p.1.2.all fun t =>
          (Nat.Partrec.Code.evaln (Nat.unpair p.2.1).1 c0 t.2).isSome) :=
    Primrec.list_all hf hp
  have hn : Primrec (fun p : H10Input × ℕ × Bool => p.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hI2 :
      Primrec (fun p : H10Input × ℕ × Bool =>
        (p.1.1, p.1.2.map fun t =>
          (t.1, (Nat.Partrec.Code.evaln (Nat.unpair p.2.1).1 c0 t.2).getD 0))) :=
    Primrec.pair hn hL2
  have hb : Primrec (fun p : H10Input × ℕ × Bool => p.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hinner :
      Primrec
        (fun p : H10Input × ℕ × Bool => ((Nat.unpair p.2.1).2, p.2.2)) :=
    Primrec.pair ht2 hb
  have hp2 :
      Primrec (fun p : H10Input × ℕ × Bool =>
        ((p.1.1, p.1.2.map fun t =>
          (t.1, (Nat.Partrec.Code.evaln (Nat.unpair p.2.1).1 c0 t.2).getD 0)),
          (Nat.unpair p.2.1).2, p.2.2)) :=
    Primrec.pair hI2 hinner
  have hchi :
      Computable (fun p : H10Input × ℕ × Bool =>
        chi2 ((p.1.1, p.1.2.map fun t =>
          (t.1, (Nat.Partrec.Code.evaln (Nat.unpair p.2.1).1 c0 t.2).getD 0)),
          (Nat.unpair p.2.1).2, p.2.2)) :=
    hchi2comp.comp hp2.to_comp
  have hokc :
      Computable (fun p : H10Input × ℕ × Bool =>
        p.1.2.all fun t =>
          (Nat.Partrec.Code.evaln (Nat.unpair p.2.1).1 c0 t.2).isSome) :=
    hok.to_comp
  have hand : Computable₂ and := Primrec.and.to_comp
  have hchi1 :
      Computable (fun p : H10Input × ℕ × Bool =>
        (p.1.2.all fun t =>
          (Nat.Partrec.Code.evaln (Nat.unpair p.2.1).1 c0 t.2).isSome) &&
          chi2 ((p.1.1, p.1.2.map fun t =>
            (t.1, (Nat.Partrec.Code.evaln (Nat.unpair p.2.1).1 c0 t.2).getD 0)),
            (Nat.unpair p.2.1).2, p.2.2)) :=
    hand.comp hokc hchi
  refine ⟨fun p =>
    ((p.1.2.all fun t =>
      (Nat.Partrec.Code.evaln (Nat.unpair p.2.1).1 c0 t.2).isSome) &&
      chi2 ((p.1.1, p.1.2.map fun t =>
        (t.1, (Nat.Partrec.Code.evaln (Nat.unpair p.2.1).1 c0 t.2).getD 0)),
        (Nat.unpair p.2.1).2, p.2.2)) = true,
    Cslib.Decidability.tm2Decidable_iff_computablePred.mpr
      (ComputablePred.computable_iff.mpr ⟨_, hchi1, rfl⟩),
    fun I hI => ?_⟩
  constructor
  · obtain ⟨hn, hL⟩ := hI
    have hex :
        ∀ t ∈ I.2, ∃ k, ∃ d a,
          E₁.val t.2 = some a ∧
            Nat.Partrec.Code.evaln k c0 t.2 = some d ∧
            E₂.val d = some a := by
      intro t ht
      obtain ⟨_, ⟨a, ha⟩⟩ := hL t ht
      obtain ⟨d, hdmem, hdval⟩ := hgspec t.2 a ha
      have hdmem' : d ∈ c0.eval t.2 := by simpa [←hc0] using hdmem
      obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hdmem'
      exact ⟨k, d, a, ha, Option.mem_def.mp hk, hdval⟩
    have hmono :
        ∀ (t : List ℕ × ℕ) (k K : ℕ), k ≤ K →
          (∃ d a,
            E₁.val t.2 = some a ∧
              Nat.Partrec.Code.evaln k c0 t.2 = some d ∧
              E₂.val d = some a) →
          ∃ d a,
            E₁.val t.2 = some a ∧
              Nat.Partrec.Code.evaln K c0 t.2 = some d ∧
              E₂.val d = some a := by
      intro t k K hle ⟨d, a, ha, heq, hdval⟩
      have hmem : d ∈ Nat.Partrec.Code.evaln k c0 t.2 :=
        Option.mem_def.mpr heq
      have hmemK : d ∈ Nat.Partrec.Code.evaln K c0 t.2 :=
        Nat.Partrec.Code.evaln_mono hle hmem
      exact ⟨d, a, ha, Option.mem_def.mp hmemK, hdval⟩
    obtain ⟨K, hK⟩ : ∃ K, ∀ t ∈ I.2, ∃ d a,
        E₁.val t.2 = some a ∧
          Nat.Partrec.Code.evaln K c0 t.2 = some d ∧
          E₂.val d = some a := by
      obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
        ((Filter.eventually_all_finite (List.finite_toSet I.2)).mpr fun t ht => by
          obtain ⟨k, hk⟩ := hex t ht
          exact Filter.eventually_atTop.mpr ⟨k, fun K hK => hmono t k K hK hk⟩)
      exact ⟨K₀, fun t ht => hK₀ K₀ le_rfl t ht⟩
    have hokK :
        (I.2.all fun t =>
          (Nat.Partrec.Code.evaln K c0 t.2).isSome) = true := by
      rw [List.all_eq_true]
      intro t ht
      obtain ⟨d, a, _, heq, _⟩ := hK t ht
      simp [heq]
    have hI2 :
        H10Input.IsInstance A E₂
          (I.1, I.2.map fun t =>
            (t.1, (Nat.Partrec.Code.evaln K c0 t.2).getD 0)) := by
      constructor
      · exact hn
      · intro t2 ht2
        rw [List.mem_map] at ht2
        obtain ⟨t, ht, rfl⟩ := ht2
        obtain ⟨hlen, _⟩ := hL t ht
        obtain ⟨d, a, _, heq, hdval⟩ := hK t ht
        have hget : (Nat.Partrec.Code.evaln K c0 t.2).getD 0 = d := by
          simp [heq]
        constructor
        · simpa using hlen
        · exact ⟨a, by simpa [hget] using hdval⟩
    obtain ⟨t2, b, ht2b⟩ := (hV₂tc _ hI2).1
    have ht2b' :
        chi2 ((I.1, I.2.map fun t =>
          (t.1, (Nat.Partrec.Code.evaln K c0 t.2).getD 0)), t2, b) = true :=
      ht2b
    refine ⟨Nat.pair K t2, b, ?_⟩
    simp [Nat.unpair_pair, hokK, ht2b']
  · intro t b ht
    obtain ⟨hn, hL⟩ := hI
    have hconj :
        (I.2.all fun t₁ =>
          (Nat.Partrec.Code.evaln (Nat.unpair t).1 c0 t₁.2).isSome) = true ∧
          chi2 ((I.1, I.2.map fun t₁ =>
            (t₁.1, (Nat.Partrec.Code.evaln (Nat.unpair t).1 c0 t₁.2).getD 0)),
            (Nat.unpair t).2, b) = true := by
      simpa [Bool.and_eq_true] using ht
    obtain ⟨hok, hchi⟩ := hconj
    have hall :
        ∀ t₁ ∈ I.2,
          (Nat.Partrec.Code.evaln (Nat.unpair t).1 c0 t₁.2).isSome = true :=
      List.all_eq_true.mp hok
    have hcorr :
        ∀ t₁ ∈ I.2, ∃ d a,
          E₁.val t₁.2 = some a ∧
            Nat.Partrec.Code.evaln (Nat.unpair t).1 c0 t₁.2 = some d ∧
            E₂.val d = some a := by
      intro t₁ ht₁
      have hisSome := hall t₁ ht₁
      obtain ⟨_, ⟨a, ha⟩⟩ := hL t₁ ht₁
      cases heq : Nat.Partrec.Code.evaln (Nat.unpair t).1 c0 t₁.2 with
      | none => simp [heq] at hisSome
      | some d =>
        obtain ⟨d', hdmem, hdval⟩ := hgspec t₁.2 a ha
        have hmem : d ∈ Nat.Partrec.Code.evaln (Nat.unpair t).1 c0 t₁.2 :=
          Option.mem_def.mpr heq
        have hsound : d ∈ c0.eval t₁.2 :=
          Nat.Partrec.Code.evaln_sound hmem
        have hgmem : d ∈ g t₁.2 := by simpa [hc0] using hsound
        have hdd : d = d' := Part.mem_unique hgmem hdmem
        have hdval' : E₂.val d = some a := by simpa [hdd] using hdval
        exact ⟨d, a, ha, rfl, hdval'⟩
    have hI2c :
        H10Input.IsInstance A E₂
          (I.1, I.2.map fun t₁ =>
            (t₁.1, (Nat.Partrec.Code.evaln (Nat.unpair t).1 c0 t₁.2).getD 0)) := by
      constructor
      · exact hn
      · intro t2 ht2
        rw [List.mem_map] at ht2
        obtain ⟨t₁, ht₁, rfl⟩ := ht2
        obtain ⟨hlen, _⟩ := hL t₁ ht₁
        obtain ⟨d, a, _, heq, hdval⟩ := hcorr t₁ ht₁
        have hget :
            (Nat.Partrec.Code.evaln (Nat.unpair t).1 c0 t₁.2).getD 0 = d := by
          simp [heq]
        constructor
        · simpa using hlen
        · exact ⟨a, by simpa [hget] using hdval⟩
    have hiff2 :
        b = true ↔
          H10Input.IsYes A E₂
            (I.1, I.2.map fun t₁ =>
              (t₁.1, (Nat.Partrec.Code.evaln (Nat.unpair t).1 c0 t₁.2).getD 0)) :=
      (hV₂tc _ hI2c).2 _ _ hchi
    have hpoint :
        ∀ t₁ ∈ I.2,
          (MvPolynomial.C ((E₁.val t₁.2).getD 0) *
              ∏ i : Fin I.1, MvPolynomial.X i ^ t₁.1.getD i 0 :
            MvPolynomial (Fin I.1) A) =
            MvPolynomial.C
              ((E₂.val
                ((t₁.1, (Nat.Partrec.Code.evaln (Nat.unpair t).1 c0 t₁.2).getD 0)).2).getD 0) *
              ∏ i : Fin I.1, MvPolynomial.X i ^
                ((t₁.1, (Nat.Partrec.Code.evaln (Nat.unpair t).1 c0 t₁.2).getD 0)).1.getD
                  i 0 := by
      intro t₁ ht₁
      obtain ⟨d, a, ha, heq, hdval⟩ := hcorr t₁ ht₁
      have hget :
          (Nat.Partrec.Code.evaln (Nat.unpair t).1 c0 t₁.2).getD 0 = d := by
        simp [heq]
      have hC1 : ((E₁.val t₁.2).getD 0 : A) = a := by simp [ha]
      have hC2 :
          ((E₂.val
            ((t₁.1, (Nat.Partrec.Code.evaln (Nat.unpair t).1 c0 t₁.2).getD 0)).2).getD
            0 : A) = a := by
        simp [hget, hdval]
      simp [hC1, hC2]
    have hmaps :
        (I.2.map fun t₁ =>
          (MvPolynomial.C ((E₁.val t₁.2).getD 0) *
              ∏ i : Fin I.1, MvPolynomial.X i ^ t₁.1.getD i 0 :
            MvPolynomial (Fin I.1) A)) =
          I.2.map fun t₁ =>
            (MvPolynomial.C
                ((E₂.val
                  ((t₁.1, (Nat.Partrec.Code.evaln (Nat.unpair t).1 c0 t₁.2).getD
                    0)).2).getD 0) *
                ∏ i : Fin I.1, MvPolynomial.X i ^
                  ((t₁.1, (Nat.Partrec.Code.evaln (Nat.unpair t).1 c0 t₁.2).getD
                    0)).1.getD i 0 :
              MvPolynomial (Fin I.1) A) :=
      List.map_congr_left hpoint
    have hpoly :
        H10Input.poly A E₁ I =
          H10Input.poly A E₂
            (I.1, I.2.map fun t₁ =>
              (t₁.1, (Nat.Partrec.Code.evaln (Nat.unpair t).1 c0 t₁.2).getD 0)) := by
      unfold H10Input.poly
      simp only
      rw [List.map_map, Function.comp_def, hmaps]
    have hYes :
        H10Input.IsYes A E₁ I ↔
          H10Input.IsYes A E₂
            (I.1, I.2.map fun t₁ =>
              (t₁.1, (Nat.Partrec.Code.evaln (Nat.unpair t).1 c0 t₁.2).getD 0)) := by
      unfold H10Input.IsYes
      rw [hpoly]
    exact hiff2.trans hYes.symm

/-- **Hilbert's tenth problem over a ring does not depend on the coding.** Let $R$ be a
commutative ring with $1$ and $A \subseteq R$ a countable subring. If two codings $E_1$ and $E_2$
of $A$ (equality, addition and multiplication computable on codes) can each be converted into the
other by a Turing machine, then Hilbert's tenth problem over $R$ with coefficients in $A$ is
decidable for $E_1$ exactly when it is decidable for $E_2$ (`HilbertTenthDecidable`). This is why
the sources leave the coding implicit.

Source: B. Poonen, *Using elliptic curves of rank one towards the undecidability of Hilbert's
tenth problem over rings of algebraic integers*, ANTS-V, LNCS 2369, Springer, 2002, pp. 33–42,
introduction (arXiv:math/0204001); K. Eisenträger and A. Shlapentokh, *Hilbert's tenth problem
over function fields of positive characteristic not containing the algebraic closure of a finite
field*, J. Eur. Math. Soc. 19 (2017), 2103–2138, introduction (arXiv:1306.2669); J. Koenigsmann,
*Undecidability in number theory*, in Model Theory in Algebra, Analysis and Arithmetic, LNM 2111,
Springer, 2014, pp. 159–195, §§3, 5 (arXiv:1309.0441). -/
public theorem hilbertTenthDecidable_congr {R : Type*} [CommRing R] (A : Subring R)
    {E₁ E₂ : Coding A} (h₁₂ : E₁.ConvertsTo E₂) (h₂₁ : E₂.ConvertsTo E₁) :
    HilbertTenthDecidable A E₁ ↔ HilbertTenthDecidable A E₂ :=
  ⟨transfer A h₂₁, transfer A h₁₂⟩

end Cslib.HilbertTenthOverRingWanted
