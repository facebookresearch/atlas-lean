/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Register.MyhillNerode
public import CSLibExt.Foundations.Nominal.PartitionBound

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Deterministic collapse for NRA ∩ co-NRA and URA universality

This module formalizes the primary theorem and Section 7 application of Klin, Lasota, and
Toruńczyk (FoSSaCS 2021):

* **Theorem 1** (`nra_and_coNra_imp_dra`, `draRecognizable_iff_nra_and_coNra`): over equality
  atoms, if a data language and its complement are both recognizable by nondeterministic register
  automata without guessing, then both are recognizable by deterministic register automata
  (`NRA ∩ co-NRA = DRA`).
* **Corollary 1** (`ura_reachable_card_le`): for any universal unambiguous register automaton over
  equality atoms whose reachable configurations are all nonempty, the number of configurations
  reachable along any input word is bounded by a computable constant `M`.
* **Truncated powerset automaton** (`truncatedPowersetDA`,
  `truncatedPowersetDA_universal_iff`): the orbit-finite deterministic automaton on sets of at most
  `M` configurations recognizes a sublanguage of `L(A)` that is universal iff `L(A)` is universal,
  yielding the reduction behind Theorem 4 (decidability of URA universality).

## References

* B. Klin, S. Lasota, and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
  Deterministic, for Data Languages*, FoSSaCS 2021, Theorem 1, Section 6, Corollary 1, and
  Section 7.
-/

@[expose] public section

namespace Cslib.Automata.Register

open Cslib.Nominal Cslib.Language
open scoped Pointwise

/-! ### Theorem 1: `NRA ∩ co-NRA = DRA` over equality atoms -/

section Theorem1

/-- Package a configuration language of an equality-atom NRA as a finitely supported subset of
`DataWord S Atom`. -/
private def configFSSet {Atom S Q : Type*} [DecidableEq Atom] {r : ℕ}
    (A : RegisterAutomaton (eqStructure Atom) S Q r) (c : Config Q Atom r) :
    FSSet Atom (DataWord S Atom) where
  carrier := DataWord.ofLang (A.configLang c)
  finiteSupport := ⟨c.atoms, A.configLang_supported c⟩

private theorem configFSSet_smul {Atom S Q : Type*} [DecidableEq Atom] {r : ℕ}
    (A : RegisterAutomaton (eqStructure Atom) S Q r) (π : Equiv.Perm Atom) (c : Config Q Atom r) :
    configFSSet A (π • c) = π • configFSSet A c := by
  ext w
  let π' : RelAut (eqStructure Atom) := (RelAut.eqAutEquivPerm Atom).symm π
  have h1 : A.configLang (π' • c) = actLang π' (A.configLang c) := A.configLang_smul π' c
  change w ∈ DataWord.ofLang (A.configLang (π' • c)) ↔ w ∈ π • DataWord.ofLang (A.configLang c)
  rw [h1, DataWord.smul_ofLang]
  rfl

private theorem card_permSupp_configFSSet_le {Atom S Q : Type*} [Infinite Atom] [DecidableEq Atom]
    {r : ℕ} (A : RegisterAutomaton (eqStructure Atom) S Q r) (c : Config Q Atom r) :
    (permSupp (Atom := Atom) (configFSSet A c)).card ≤ r := by
  have hsup : MulAction.Supports (Equiv.Perm Atom) (c.atoms : Set Atom) (configFSSet A c) :=
    FSSet.supports_iff_carrier.mpr (A.configLang_supported c)
  exact (Finset.card_le_card (permSupp_subset hsup)).trans c.card_atoms_le

/-- For a register automaton over any relational structure, a suffix `w` belongs to the left
quotient by `v` exactly when some configuration reachable along `v` accepts `w`. -/
private theorem mem_leftQuotient_iff {Sig : ℕ → Type*} {Atom S Q : Type*}
    {M : RelStructure Sig Atom} {r : ℕ} (A : RegisterAutomaton M S Q r) (v w : List (S × Atom)) :
    w ∈ A.language.leftQuotient v ↔ ∃ c ∈ A.reachable v, w ∈ A.configLang c :=
  (Set.ext_iff.mp (A.leftQuotient_language v) w).trans
    (Set.mem_iUnion₂.trans (by simp only [exists_prop]; rfl))

/-- Let `A` be a register automaton with finite control over atoms with decidable equality and no
other relations. If `ℱ` contains every configuration language of `A` as a finitely supported set,
then for any prefix `v` the left quotient by `v` is a finite union of carriers of members of `ℱ`. -/
private theorem exists_cover_leftQuotient {Atom S Q : Type*} [DecidableEq Atom] [Finite Q] {r : ℕ}
    (A : RegisterAutomaton (eqStructure Atom) S Q r) {ℱ : Set (FSSet Atom (DataWord S Atom))}
    (hℱ : ∀ c, configFSSet A c ∈ ℱ) (v : List (S × Atom)) :
    ∃ 𝒰 : Finset (Set (DataWord S Atom)), (↑𝒰 : Set (Set (DataWord S Atom))) ⊆
      FSSet.carrier '' ℱ ∧ ⋃ F ∈ 𝒰, F = DataWord.ofLang (A.language.leftQuotient v) := by
  classical
  refine ⟨(A.reachable_finite v).toFinset.image fun c => DataWord.ofLang (A.configLang c), ?_, ?_⟩
  · intro K hK
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hK)
    exact ⟨configFSSet A c, hℱ c, rfl⟩
  · ext w
    rw [DataWord.mem_ofLang, mem_leftQuotient_iff]
    simp

/-- Upper bound `q₁ * (r₁ + 1) ^ r₁ + q₂ * (r₂ + 1) ^ r₂` on the number of configuration orbits of
two input automata with `q₁, q₂` control states and `r₁, r₂` registers. -/
def pairOrbitBound (q₁ r₁ q₂ r₂ : ℕ) : ℕ := q₁ * (r₁ + 1) ^ r₁ + q₂ * (r₂ + 1) ^ r₂

/-- Positive register budget `max 1 (splitSupportBound (2 * d) l d)` for determinizing a
complementary pair with at most `l` configuration orbits and at most `d` registers per side. -/
def detRegisterBound (l d : ℕ) : ℕ := max 1 (splitSupportBound (2 * d) l d)

/-- **Quantitative determinization.** For concrete no-guessing automata with complementary
languages, the split bounds give a positive register budget and a bound on finite control.
The register and control bounds are numerical; the existence proof need not compute a machine. -/
theorem exists_dra_of_complementary_nras {Atom S Q₁ Q₂ : Type*} [Infinite Atom] [Finite S]
    [Finite Q₁] [Finite Q₂] {r₁ r₂ : ℕ} {L : Language (S × Atom)}
    (A : RegisterAutomaton (eqStructure Atom) S Q₁ r₁)
    (B : RegisterAutomaton (eqStructure Atom) S Q₂ r₂) (hAL : A.language = L)
    (hBL : B.language = Lᶜ) :
    let l := pairOrbitBound (Nat.card Q₁) r₁ (Nat.card Q₂) r₂
    let d := max r₁ r₂
    let r := detRegisterBound l d
    ∃ n ≤ splitOrbitBound l d * r ^ r, ∃ D : RegisterAutomaton (eqStructure Atom) S (Fin n) r,
      D.IsDeterministic ∧ D.language = L := by
  classical
  have hL_eqv : IsEquivariantLang (Equiv.Perm Atom) L := by
    rw [← hAL]
    intro π
    exact A.language_equivariant ((RelAut.eqAutEquivPerm Atom).symm π)
  -- Disjoint union of configurations of `A` and `B`, mapped to their finitely supported languages.
  let cfgToFS : Config Q₁ Atom r₁ ⊕ Config Q₂ Atom r₂ → FSSet Atom (DataWord S Atom)
    | .inl c => configFSSet A c
    | .inr c => configFSSet B c
  have hcfgToFS_eqv : ∀ (π : Equiv.Perm Atom) (c : Config Q₁ Atom r₁ ⊕ Config Q₂ Atom r₂),
      cfgToFS (π • c) = π • cfgToFS c := by
    intro π c
    cases c with
    | inl c => exact configFSSet_smul A π c
    | inr c => exact configFSSet_smul B π c
  let ℱ : Set (FSSet Atom (DataWord S Atom)) := Set.range cfgToFS
  have hℱinv : ∀ π : Equiv.Perm Atom, ∀ {F}, F ∈ ℱ → π • F ∈ ℱ := by
    rintro π _ ⟨c, rfl⟩
    exact ⟨π • c, hcfgToFS_eqv π c⟩
  let l : ℕ := Nat.card Q₁ * (r₁ + 1) ^ r₁ + Nat.card Q₂ * (r₂ + 1) ^ r₂
  let d : ℕ := max r₁ r₂
  have hCorb : HasAtMostOrbits (Equiv.Perm Atom)
      (Set.univ : Set (Config Q₁ Atom r₁ ⊕ Config Q₂ Atom r₂)) l := by
    have hsum := (Config.hasAtMostOrbits_config Q₁ Atom r₁).sum
      (Config.hasAtMostOrbits_config Q₂ Atom r₂)
    have huniv : (Sum.inl '' (Set.univ : Set (Config Q₁ Atom r₁)) ∪
        Sum.inr '' (Set.univ : Set (Config Q₂ Atom r₂))) = Set.univ := by
      ext c; cases c <;> simp
    rwa [huniv] at hsum
  have hℱorb : HasAtMostOrbits (Equiv.Perm Atom) ℱ l := by
    simpa [ℱ, Set.image_univ] using hCorb.image hcfgToFS_eqv
  have hℱdim : ∀ F ∈ ℱ, (permSupp (Atom := Atom) F).card ≤ d := by
    rintro _ ⟨c, rfl⟩
    cases c with
    | inl c => exact (card_permSupp_configFSSet_le A c).trans (le_max_left _ _)
    | inr c => exact (card_permSupp_configFSSet_le B c).trans (le_max_right _ _)
  -- Lemma 1: the set of splits of `ℱ` has at most `splitOrbitBound l d` orbits.
  have hSplitsOrb := hasAtMostOrbits_splits hℱinv hℱorb hℱdim
  -- Every word `v` induces a split `(U_v, V_v)` of `ℱ`.
  have hwordSplit : ∀ v : List (S × Atom),
      IsSplit (FSSet.carrier '' ℱ)
        (DataWord.ofLang (L.leftQuotient v)) (DataWord.ofLang (Lᶜ.leftQuotient v)) := by
    refine fun v => ⟨Set.eq_univ_of_forall fun w => em _,
      Set.disjoint_left.mpr fun w hw₁ hw₂ => hw₂ hw₁, ?_, ?_⟩
    · exact hAL ▸ exists_cover_leftQuotient A (fun c => Set.mem_range_self (Sum.inl c)) v
    · exact hBL ▸ exists_cover_leftQuotient B (fun c => Set.mem_range_self (Sum.inr c)) v
  -- Embed `DataNerodeClass L hL_eqv` equivariantly and injectively into the splits of `ℱ`.
  let toSplit : DataNerodeClass L hL_eqv →
      Set (DataWord S Atom) × Set (DataWord S Atom) := fun q =>
    Quotient.lift (s := nerodeSetoid L)
      (fun v => (DataWord.ofLang (L.leftQuotient v), DataWord.ofLang (Lᶜ.leftQuotient v)))
      (by
        intro u v huv
        have h1 : L.leftQuotient u = L.leftQuotient v := huv
        have h2 : Lᶜ.leftQuotient u = Lᶜ.leftQuotient v := by
          ext z
          exact not_congr ((nerodeRel_iff.mp huv) z)
        rw [h1, h2]) q.toNerode
  have htoSplit_eqv : ∀ (π : Equiv.Perm Atom) (q : DataNerodeClass L hL_eqv),
      toSplit (π • q) = π • toSplit q := by
    intro π q
    rcases q with ⟨q⟩
    induction q using Quotient.inductionOn with
    | _ v =>
      have hleft : ∀ (K : Language (S × Atom)), IsEquivariantLang (Equiv.Perm Atom) K →
          DataWord.ofLang (K.leftQuotient (actWord π v)) =
            π • DataWord.ofLang (K.leftQuotient v) := by
        intro K hK
        ext w
        rw [Set.mem_smul_set_iff_inv_smul_mem, DataWord.mem_ofLang, DataWord.mem_ofLang,
          Language.mem_leftQuotient, Language.mem_leftQuotient]
        have h := isEquivariantLang_iff.mp hK π⁻¹ (actWord π v ++ w.toList)
        simpa [actWord_append, actWord_inv_cancel] using h.symm
      exact Prod.ext (hleft L hL_eqv) (hleft Lᶜ hL_eqv.compl)
  have htoSplit_maps : Set.MapsTo toSplit Set.univ
      {p : Set (DataWord S Atom) × Set (DataWord S Atom) |
        IsSplit (FSSet.carrier '' ℱ) p.1 p.2} := by
    intro q _
    rcases q with ⟨q⟩
    induction q using Quotient.inductionOn with
    | _ v => exact hwordSplit v
  have htoSplit_inj : Set.InjOn toSplit Set.univ := by
    intro q₁ _ q₂ _ hEq
    rcases q₁ with ⟨q₁⟩
    rcases q₂ with ⟨q₂⟩
    induction q₁ using Quotient.inductionOn with
    | _ u =>
      induction q₂ using Quotient.inductionOn with
      | _ v =>
        have h1 : DataWord.ofLang (L.leftQuotient u) = DataWord.ofLang (L.leftQuotient v) :=
          congrArg Prod.fst hEq
        exact DataNerodeClass.ext (Quotient.sound (DataWord.ofLang_injective h1))
  have hNerodeOrb : HasAtMostOrbits (Equiv.Perm Atom)
      (Set.univ : Set (DataNerodeClass L hL_eqv)) (splitOrbitBound l d) :=
    hSplitsOrb.of_injOn htoSplit_eqv htoSplit_maps htoSplit_inj (fun _ _ _ => Set.mem_univ _)
  have hdim (q : DataNerodeClass L hL_eqv) :
      (permSupp (Atom := Atom) q).card ≤ detRegisterBound l d := by
    obtain ⟨T, hT, hU, hV⟩ :=
      splits_support_card_le hℱinv hℱorb hℱdim (htoSplit_maps (Set.mem_univ q))
    have hs : MulAction.Supports (Equiv.Perm Atom) (T : Set Atom) q := by
      intro π hπ
      apply htoSplit_inj (Set.mem_univ _) (Set.mem_univ _)
      rw [htoSplit_eqv]
      exact Prod.ext (hU π hπ) (hV π hπ)
    exact ((Finset.card_le_card (permSupp_subset hs)).trans hT).trans (le_max_right _ _)
  exact exists_dra_of_nerode_bounds hL_eqv (Nat.zero_lt_one.trans_le (Nat.le_max_left _ _))
    hNerodeOrb hdim

/-- **Theorem 1** (Klin, Lasota, and Toruńczyk, FoSSaCS 2021): over equality atoms, if a data
language `L` and its complement `Lᶜ` are both recognizable by nondeterministic register automata
(without guessing), then both `L` and `Lᶜ` are recognizable by deterministic register automata. -/
theorem nra_and_coNra_imp_dra {Atom S : Type*} [Infinite Atom] [Finite S]
    {L : Language (S × Atom)}
    (hL : IsNRARecognizable (eqStructure Atom) L)
    (hLc : IsNRARecognizable (eqStructure Atom) Lᶜ) :
    IsDRARecognizable (eqStructure Atom) L ∧ IsDRARecognizable (eqStructure Atom) Lᶜ := by
  obtain ⟨r₁, _, Q₁, _, A, hAL⟩ := hL
  obtain ⟨r₂, _, Q₂, _, B, hBL⟩ := hLc
  obtain ⟨n, _, D, hD, hDL⟩ := exists_dra_of_complementary_nras A B hAL hBL
  have hr : 0 < detRegisterBound (pairOrbitBound (Nat.card Q₁) r₁ (Nat.card Q₂) r₂) (max r₁ r₂) :=
    Nat.zero_lt_one.trans_le (Nat.le_max_left _ _)
  have h : IsDRARecognizable (eqStructure Atom) L := ⟨_, hr, Fin n, inferInstance, D, hD, hDL⟩
  exact ⟨h, h.compl⟩

/-- Equality of language classes over equality atoms (Klin, Lasota, and Toruńczyk, FoSSaCS 2021):
`DRA = NRA ∩ co-NRA`. -/
theorem draRecognizable_iff_nra_and_coNra {Atom S : Type*} [Infinite Atom] [Finite S]
    {L : Language (S × Atom)} :
    IsDRARecognizable (eqStructure Atom) L ↔
      IsNRARecognizable (eqStructure Atom) L ∧ IsNRARecognizable (eqStructure Atom) Lᶜ :=
  ⟨fun h => ⟨h.toNRA, h.compl.toNRA⟩, fun ⟨hL, hLc⟩ => (nra_and_coNra_imp_dra hL hLc).1⟩

end Theorem1

/-! ### Section 7: Corollary 1 and the truncated powerset automaton for URA -/

section URA

variable {Sig : ℕ → Type*} {Atom S Q : Type*} {M : RelStructure Sig Atom} {r : ℕ}

/-- Given a run from `c₁` to `c` on `w` and a configuration trace from `c` to `c'` on `u` in the
same register automaton, there is a trace from `c₁` to `c'` on `w ++ u` visiting `c` after `w`.
Each trace includes its start and one configuration reached by a step for each input letter. -/
private theorem exists_trace_append {A : RegisterAutomaton M S Q r}
    {c₁ c c' : Config Q Atom r} {w u : List (S × Atom)} (h : A.Run c₁ w c)
    (hu : ∃ cs : List (Config Q Atom r), ∃ hlen : cs.length = u.length + 1,
      cs[0]'(by omega) = c ∧ cs[u.length]'(by omega) = c' ∧ ∀ (i : ℕ) (hi : i < u.length),
        A.Step (cs[i]'(by omega)) (u[i]'hi) (cs[i + 1]'(by omega))) :
    ∃ cs : List (Config Q Atom r), ∃ hlen : cs.length = (w ++ u).length + 1,
      cs[0]'(by omega) = c₁ ∧ cs[(w ++ u).length]'(by omega) = c' ∧
      (∀ (i : ℕ) (hi : i < (w ++ u).length),
        A.Step (cs[i]'(by omega)) ((w ++ u)[i]'hi) (cs[i + 1]'(by omega))) ∧
      cs[w.length]'(by simp [hlen]) = c := by
  induction h with
  | nil c =>
    obtain ⟨cs, hlen, h0, hlast, hsteps⟩ := hu
    exact ⟨cs, hlen, h0, hlast, hsteps, h0⟩
  | @cons c c₁ c₂ p w hs _ ih =>
    obtain ⟨cs, hlen, h0, hlast, hsteps, hmid⟩ := ih hu
    refine ⟨c :: cs, by simp [hlen], rfl, by simpa using hlast, ?_, by simpa using hmid⟩
    rintro (_ | i) hi
    · simpa [h0] using hs
    · simpa using hsteps i (Nat.lt_of_succ_lt_succ hi)

/-- Concatenate two run traces sharing their middle configuration. -/
private theorem isAcceptingRunTrace_of_split {A : RegisterAutomaton M S Q r}
    {q₀ : Q} (hq₀ : q₀ ∈ A.init) {w u : List (S × Atom)} {c c' : Config Q Atom r}
    (h₁ : A.Run (Config.init q₀) w c) (h₂ : A.Run c u c') (hacc : c'.state ∈ A.accept) :
    ∃ cs : List (Config Q Atom r), ∃ hlen : cs.length = (w ++ u).length + 1,
      A.IsAcceptingRunTrace (w ++ u) cs ∧ cs[w.length]'(by simp [hlen]) = c := by
  obtain ⟨cs₂, hlen₂, h0₂, hlast₂, hsteps₂, -⟩ :=
    exists_trace_append (u := []) h₂ ⟨[c'], rfl, rfl, rfl, by simp⟩
  obtain ⟨cs, hlen, h0, hlast, hsteps, hmid⟩ := exists_trace_append h₁
    ⟨cs₂, by simpa using hlen₂, h0₂, by simpa using hlast₂, by simpa using hsteps₂⟩
  refine ⟨cs, hlen, ⟨⟨hlen, ⟨q₀, hq₀, h0⟩, hsteps⟩, by omega, ?_⟩, hmid⟩
  have hlen' : cs.length - 1 = (w ++ u).length := by omega
  simpa only [hlen', hlast] using hacc

/-- In an unambiguous register automaton, configurations reachable along the same prefix `w` have
pairwise disjoint configuration languages. -/
theorem configLang_disjoint_of_isUnambiguous {A : RegisterAutomaton M S Q r}
    (hURA : A.IsUnambiguous) {w : List (S × Atom)} {c₁ c₂ : Config Q Atom r}
    (hc₁ : c₁ ∈ A.reachable w) (hc₂ : c₂ ∈ A.reachable w) (hne : c₁ ≠ c₂) :
    Disjoint (A.configLang c₁ : Set (List (S × Atom))) (A.configLang c₂) := by
  refine Set.disjoint_left.mpr fun u hu₁ hu₂ => ?_
  obtain ⟨q₁, hq₁, hr₁⟩ := hc₁
  obtain ⟨q₂, hq₂, hr₂⟩ := hc₂
  obtain ⟨c₁', hs₁, hacc₁⟩ := hu₁
  obtain ⟨c₂', hs₂, hacc₂⟩ := hu₂
  obtain ⟨cs₁, hlen₁, htr₁, hmid₁⟩ := isAcceptingRunTrace_of_split hq₁ hr₁ hs₁ hacc₁
  obtain ⟨cs₂, hlen₂, htr₂, hmid₂⟩ := isAcceptingRunTrace_of_split hq₂ hr₂ hs₂ hacc₂
  have hcsEq : cs₁ = cs₂ := hURA (w ++ u) cs₁ cs₂ htr₁ htr₂
  apply hne
  rw [← hmid₁, ← hmid₂]
  subst hcsEq
  rfl

/-- **Corollary 1** (Klin, Lasota, and Toruńczyk, FoSSaCS 2021): let `A` be a universal
unambiguous register automaton over equality atoms whose reachable configurations are all nonempty.
Then along every input word `w`, `A` reaches at most
`partitionSizeBound (Nat.card Q * (r + 1) ^ r) r` distinct configurations. -/
theorem ura_reachable_card_le {Atom S Q : Type*} [Infinite Atom] [Finite Q] {r : ℕ}
    (A : RegisterAutomaton (eqStructure Atom) S Q r)
    (hURA : A.IsUnambiguous)
    (hNonempty : ∀ w, ∀ c ∈ A.reachable w, (A.configLang c : Set (List (S × Atom))).Nonempty)
    (hUniv : A.language = Set.univ) (w : List (S × Atom)) :
    Nat.card (A.reachable w) ≤ partitionSizeBound (Nat.card Q * (r + 1) ^ r) r := by
  classical
  let l : ℕ := Nat.card Q * (r + 1) ^ r
  let ℱ : Set (FSSet Atom (DataWord S Atom)) := Set.range (configFSSet A)
  have hℱinv : ∀ π : Equiv.Perm Atom, ∀ {F}, F ∈ ℱ → π • F ∈ ℱ := by
    rintro π _ ⟨c, rfl⟩
    exact ⟨π • c, configFSSet_smul A π c⟩
  have hℱorb : HasAtMostOrbits (Equiv.Perm Atom) ℱ l := by
    simpa [ℱ, Set.image_univ] using
      (Config.hasAtMostOrbits_config Q Atom r).image (configFSSet_smul A)
  have hℱdim : ∀ F ∈ ℱ, (permSupp (Atom := Atom) F).card ≤ r := by
    rintro _ ⟨c, rfl⟩
    exact card_permSupp_configFSSet_le A c
  have hfin : (A.reachable w).Finite := A.reachable_finite w
  let Rfin : Finset (Config Q Atom r) := hfin.toFinset
  let P : Finset (FSSet Atom (DataWord S Atom)) := Rfin.image (configFSSet A)
  have hinjOn : Set.InjOn (configFSSet A) (Rfin : Set (Config Q Atom r)) := by
    intro c₁ hc₁ c₂ hc₂ hEq
    by_contra hne
    have hc₁' : c₁ ∈ A.reachable w := hfin.mem_toFinset.mp hc₁
    have hc₂' : c₂ ∈ A.reachable w := hfin.mem_toFinset.mp hc₂
    obtain ⟨u, hu⟩ := hNonempty w c₁ hc₁'
    have hdisj := configLang_disjoint_of_isUnambiguous hURA hc₁' hc₂' hne
    have hu₂ : u ∈ (A.configLang c₂ : Set (List (S × Atom))) := by
      have hcarrier : (configFSSet A c₁).carrier = (configFSSet A c₂).carrier :=
        congrArg FSSet.carrier hEq
      have := congrArg (fun K => (⟨u⟩ : DataWord S Atom) ∈ K) hcarrier
      exact this.mp hu
    exact Set.disjoint_left.mp hdisj hu hu₂
  have hPcard : P.card = Rfin.card := Finset.card_image_of_injOn hinjOn
  have hPsub : (↑P : Set (FSSet Atom (DataWord S Atom))) ⊆ ℱ := by
    intro F hF
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hF)
    exact ⟨c, rfl⟩
  have hPne : ∀ F ∈ P, F.carrier.Nonempty := by
    intro F hF
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hF
    obtain ⟨u, hu⟩ := hNonempty w c (hfin.mem_toFinset.mp hc)
    exact ⟨⟨u⟩, hu⟩
  have hPdisj : (P : Set (FSSet Atom (DataWord S Atom))).PairwiseDisjoint FSSet.carrier := by
    intro F₁ hF₁ F₂ hF₂ hne
    obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.mp hF₁
    obtain ⟨c₂, hc₂, rfl⟩ := Finset.mem_image.mp hF₂
    have hcne : c₁ ≠ c₂ := fun h => hne (congrArg (configFSSet A) h)
    have hdisj := configLang_disjoint_of_isUnambiguous hURA
      (hfin.mem_toFinset.mp hc₁) (hfin.mem_toFinset.mp hc₂) hcne
    change Disjoint (configFSSet A c₁).carrier (configFSSet A c₂).carrier
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    exact Set.disjoint_left.mp hdisj hx₁ hx₂
  have hPcov : (⋃ F ∈ P, F.carrier) = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨c, hc, hxc⟩ := (mem_leftQuotient_iff A w x.toList).mp
      (by rw [Language.mem_leftQuotient, hUniv]; exact Set.mem_univ _)
    exact Set.mem_iUnion₂.mpr ⟨configFSSet A c,
      Finset.mem_image_of_mem _ (hfin.mem_toFinset.mpr hc), hxc⟩
  have hbound : P.card ≤ partitionSizeBound l r :=
    card_le_of_isFinitePartition hℱinv hℱorb hℱdim hPsub hPne hPdisj hPcov
  have hnatCard : Nat.card (A.reachable w) = Rfin.card := by
    rw [Nat.card_coe_set_eq, ← hfin.coe_toFinset, Set.ncard_coe_finset]
  change Nat.card (A.reachable w) ≤ partitionSizeBound l r
  omega

/-- State space of the truncated powerset automaton (`Option` of sets of at most `M` configurations,
where `none` represents overflow beyond `M` reachable configurations). -/
abbrev TruncState (Q Atom : Type*) (r M : ℕ) : Type _ :=
  Option {X : Finset (Config Q Atom r) // X.card ≤ M}

/-- Action of `Equiv.Perm Atom` on subsets of at most `M` configurations. -/
@[instance_reducible]
noncomputable def instMulActionTruncState (Q Atom : Type*) (r M : ℕ) :
    MulAction (Equiv.Perm Atom) (TruncState Q Atom r M) := by
  classical
  exact
    { smul := fun π s => s.map fun X =>
        ⟨X.1.image (π • ·), Finset.card_image_le.trans X.2⟩
      one_smul := fun s => by
        cases s with
        | none => rfl
        | some X =>
          apply congrArg some
          apply Subtype.ext
          ext c
          simp
      mul_smul := fun π σ s => by
        cases s with
        | none => rfl
        | some X =>
          apply congrArg some
          apply Subtype.ext
          ext c
          simp [Finset.mem_image, mul_smul] }

/-- The truncated powerset state space `TruncState Q Atom r M` has at most
`1 + (Nat.card Q + 1) ^ M * (M * r + 1) ^ (M * r)` orbits under `Equiv.Perm Atom`. -/
theorem hasAtMostOrbits_truncState (Q Atom : Type*) [Finite Q] [Infinite Atom] (r M : ℕ) :
    letI := instMulActionTruncState Q Atom r M
    HasAtMostOrbits (Equiv.Perm Atom) (Set.univ : Set (TruncState Q Atom r M))
      (1 + (Nat.card Q + 1) ^ M * (M * r + 1) ^ (M * r)) := by
  classical
  let _ := instMulActionTruncState Q Atom r M
  let _ := Fintype.ofFinite Q
  let Tup := Option ((Fin M → Option Q) × (Fin (M * r) → Option Atom))
  -- A tuple stores at most one configuration at each position `i`.
  let item (p : (Fin M → Option Q) × (Fin (M * r) → Option Atom)) (i : Fin M) :
      Finset (Config Q Atom r) :=
    (p.1 i).elim ∅ fun q => {⟨q, fun j => p.2 (finProdFinEquiv (i, j))⟩}
  let toTrunc : Tup → TruncState Q Atom r M := fun t => t.map fun p =>
    ⟨Finset.univ.biUnion (item p), by
      refine (Finset.card_biUnion_le_card_mul _ _ 1 ?_).trans (by simp)
      intro i _
      dsimp only [item]
      cases p.1 i <;> simp⟩
  let _ : MulAction (Equiv.Perm Atom) Tup :=
    { smul := fun π t => t.map fun p => (p.1, π • p.2)
      one_smul := fun t => by
        cases t with
        | none => rfl
        | some p => exact congrArg some (Prod.ext rfl (one_smul _ _))
      mul_smul := fun π σ t => by
        cases t with
        | none => rfl
        | some p => exact congrArg some (Prod.ext rfl (mul_smul _ _ _)) }
  have htoTrunc_eqv : ∀ (π : Equiv.Perm Atom) (t : Tup), toTrunc (π • t) = π • toTrunc t := by
    rintro π (_ | p)
    · rfl
    · refine congrArg some (Subtype.ext ?_)
      change Finset.univ.biUnion (item (p.1, π • p.2)) =
        (Finset.univ.biUnion (item p)).image (π • ·)
      rw [Finset.biUnion_image]
      refine Finset.biUnion_congr rfl fun i _ => ?_
      dsimp only [item]
      cases p.1 i <;> rfl
  have htoTrunc_surj : Function.Surjective toTrunc := by
    rintro (_ | X)
    · exact ⟨none, rfl⟩
    · let L := X.1.toList
      let qs (i : Fin M) := L[i.1]?.map Config.state
      let regs (k : Fin (M * r)) :=
        let (i, j) := finProdFinEquiv.symm k
        L[i.1]?.bind (·.regs j)
      refine ⟨some (qs, regs), congrArg some (Subtype.ext (Finset.ext fun c => ?_))⟩
      change c ∈ Finset.univ.biUnion (item (qs, regs)) ↔ c ∈ X.1
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      trans ∃ i : Fin M, L[i.1]? = some c
      · refine exists_congr fun i => ?_
        simp only [item, qs, regs, Equiv.symm_apply_apply]
        cases L[i.1]? <;> simp [eq_comm]
      · rw [← Finset.mem_toList, List.mem_iff_getElem?]
        refine ⟨fun ⟨i, hi⟩ => ⟨i, hi⟩, fun ⟨i, hi⟩ => ⟨⟨i, ?_⟩, hi⟩⟩
        have hlen : L.length ≤ M := (Finset.length_toList _).trans_le X.2
        exact (List.getElem?_eq_some_iff.mp hi).choose.trans_le hlen
  -- Bound the orbits of `Tup` using `hasAtMostOrbits_fin_option Atom (M * r)`.
  obtain ⟨rRegs, hrRegs_card, -, hrRegs_cov⟩ := hasAtMostOrbits_fin_option Atom (M * r)
  let tupReps : Finset Tup :=
    insert none ((Finset.univ : Finset (Fin M → Option Q)).biUnion fun qs =>
      rRegs.image fun rg => some (qs, rg))
  have hTupOrb : HasAtMostOrbits (Equiv.Perm Atom) (Set.univ : Set Tup) tupReps.card := by
    refine ⟨tupReps, le_rfl, Set.subset_univ _, ?_⟩
    intro t _
    cases t with
    | none => exact ⟨none, Finset.mem_insert_self _ _, 1, rfl⟩
    | some p =>
      rcases p with ⟨qs, rg⟩
      obtain ⟨rg₀, hrg₀, π, hπ⟩ := hrRegs_cov rg (Set.mem_univ _)
      refine ⟨some (qs, rg₀), Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨qs, Finset.mem_univ _, Finset.mem_image_of_mem _ hrg₀⟩), π, ?_⟩
      change some (qs, π • rg₀) = some (qs, rg)
      exact congrArg (fun v => some (qs, v)) hπ
  have hcard : tupReps.card ≤ 1 + (Nat.card Q + 1) ^ M * (M * r + 1) ^ (M * r) := by
    refine (Finset.card_insert_le _ _).trans ?_
    rw [add_comm _ 1]
    refine Nat.add_le_add_left ?_ 1
    refine (Finset.card_biUnion_le_card_mul _ _ rRegs.card fun _ _ =>
      Finset.card_image_le).trans ?_
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_option, Fintype.card_fin,
      Nat.card_eq_fintype_card]
    exact Nat.mul_le_mul_left _ hrRegs_card
  have hImg := hTupOrb.image htoTrunc_eqv
  rw [Set.image_univ, htoTrunc_surj.range_eq] at hImg
  exact hImg.mono hcard

/-- The truncated powerset state space `TruncState Q Atom r M` is orbit-finite over equality
atoms. -/
theorem orbitFinite_truncState (Q Atom : Type*) [Finite Q] [Infinite Atom] (r M : ℕ) :
    letI := instMulActionTruncState Q Atom r M
    OrbitFinite (Equiv.Perm Atom) Atom (Set.univ : Set (TruncState Q Atom r M)) :=
  letI := instMulActionTruncState Q Atom r M
  (orbitFinite_iff_exists_hasAtMostOrbits (fun _ => Set.smul_set_univ)).mpr
    ⟨_, hasAtMostOrbits_truncState Q Atom r M⟩

/-- **Truncated powerset automaton** `A'` (Section 7 of Klin, Lasota, and Toruńczyk, FoSSaCS 2021):
an orbit-finite deterministic automaton tracking subsets of at most `M` reachable configurations of
`A`, moving to overflow (`none`) whenever the set size exceeds `M`. -/
noncomputable def truncatedPowersetDA {Atom S Q : Type*} [Infinite Atom] [Finite Q] {r : ℕ}
    (A : RegisterAutomaton (eqStructure Atom) S Q r) (M : ℕ) :
    letI := instMulActionTruncState Q Atom r M
    OrbitFiniteDA (Equiv.Perm Atom) Atom S (TruncState Q Atom r M) := by
  classical
  letI := instMulActionTruncState Q Atom r M
  let _ := Fintype.ofFinite Q
  let initSet : Finset (Config Q Atom r) :=
    (Finset.univ.filter fun q : Q => q ∈ A.init).image Config.init
  let nextSet (X : Finset (Config Q Atom r)) (p : S × Atom) : Finset (Config Q Atom r) :=
    (X.biUnion fun c =>
      A.rules_finite.toFinset.filter (fun t =>
        t.src = c.state ∧ t.label = p.1 ∧
          QFFormula.evalPartial (eqStructure Atom) c.regs p.2 t.guard)
      |>.image fun t => ⟨t.dst, Config.update c.regs t.store p.2⟩)
  have hmem_nextSet : ∀ X p c', c' ∈ nextSet X p ↔ ∃ c ∈ X, A.Step c p c' := by
    intro X p c'
    simp only [nextSet, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
      Set.Finite.mem_toFinset, RegisterAutomaton.Step]
    constructor
    · rintro ⟨c, hcX, t, ⟨ht, hsrc, hlab, hguard⟩, rfl⟩
      exact ⟨c, hcX, t, ht, hsrc, hlab, rfl, hguard, rfl⟩
    · rintro ⟨c, hcX, t, ht, hsrc, hlab, hdst, hguard, hregs⟩
      exact ⟨c, hcX, t, ⟨ht, hsrc, hlab, hguard⟩, Config.ext hdst hregs.symm⟩
  have hnextSet_smul : ∀ (π : Equiv.Perm Atom) X p,
      nextSet (X.image (π • ·)) (actLetter π p) = (nextSet X p).image (π • ·) := by
    intro π X p
    let π' : RelAut (eqStructure Atom) := (RelAut.eqAutEquivPerm Atom).symm π
    ext c'
    rw [hmem_nextSet, Finset.mem_image]
    constructor
    · rintro ⟨c', hc', hstep⟩
      obtain ⟨c, hcX, rfl⟩ := Finset.mem_image.mp hc'
      refine ⟨π⁻¹ • c', (hmem_nextSet X p (π⁻¹ • c')).mpr ⟨c, hcX, ?_⟩, smul_inv_smul π c'⟩
      have h1 : π' • (π⁻¹ • c') = c' := smul_inv_smul π c'
      have h2 : A.Step (π' • c) (actLetter π' p) (π' • (π⁻¹ • c')) := by
        rw [h1]
        exact hstep
      exact (A.step_aut π' (c := c) (c' := π⁻¹ • c') (p := p)).mp h2
    · rintro ⟨c₀, hc₀, rfl⟩
      obtain ⟨c, hcX, hstep⟩ := (hmem_nextSet X p c₀).mp hc₀
      refine ⟨π • c, Finset.mem_image_of_mem _ hcX, ?_⟩
      exact (A.step_aut π' (c := c) (c' := c₀) (p := p)).mpr hstep
  exact
    { start := if h : initSet.card ≤ M then some ⟨initSet, h⟩ else none
      step := fun s p =>
        match s with
        | none => none
        | some X =>
          let Y := nextSet X.1 p
          if h : Y.card ≤ M then some ⟨Y, h⟩ else none
      accept := {s | match s with | none => False | some X => ∃ c ∈ X.1, c.state ∈ A.accept}
      orbitFinite := orbitFinite_truncState Q Atom r M
      start_equivariant := fun π => by
        by_cases h : initSet.card ≤ M
        · simp only [h, ↓reduceDIte]
          apply congrArg some
          apply Subtype.ext
          ext c
          simp only [initSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
            exact ⟨q, hq, (Config.smul_init π q).symm⟩
          · rintro ⟨q, hq, rfl⟩
            exact ⟨Config.init q, ⟨q, hq, rfl⟩, Config.smul_init π q⟩
        · simp [h]; rfl
      step_equivariant := fun π s p => by
        cases s with
        | none => rfl
        | some X =>
          have hcard : (nextSet (X.1.image (π • ·)) (actLetter π p)).card =
              (nextSet X.1 p).card := by
            rw [hnextSet_smul, Finset.card_image_of_injective _ (MulAction.injective π)]
          change (let Y := nextSet (X.1.image (π • ·)) (actLetter π p)
            if h : Y.card ≤ M then some (⟨Y, h⟩ : {Z : Finset (Config Q Atom r) // Z.card ≤ M})
            else none) =
            (if h : (nextSet X.1 p).card ≤ M then
              some (⟨nextSet X.1 p, h⟩ : {Z : Finset (Config Q Atom r) // Z.card ≤ M})
            else none).map fun Z =>
              (⟨Z.1.image (π • ·), Finset.card_image_le.trans Z.2⟩ :
                {Z : Finset (Config Q Atom r) // Z.card ≤ M})
          by_cases h : (nextSet X.1 p).card ≤ M
          · have h' : (nextSet (X.1.image (π • ·)) (actLetter π p)).card ≤ M := hcard ▸ h
            simp only [h, h', ↓reduceDIte, Option.map_some]
            apply congrArg some
            apply Subtype.ext
            exact hnextSet_smul π X.1 p
          · have h' : ¬(nextSet (X.1.image (π • ·)) (actLetter π p)).card ≤ M := hcard ▸ h
            simp only [h, h', ↓reduceDIte, Option.map_none]
      accept_equivariant := fun π => by
        ext s
        rw [Set.mem_smul_set_iff_inv_smul_mem]
        cases s with
        | none => rfl
        | some X =>
          change (∃ c ∈ X.1.image (π⁻¹ • ·), c.state ∈ A.accept) ↔ ∃ c ∈ X.1, c.state ∈ A.accept
          simp only [Finset.mem_image]
          exact ⟨fun ⟨_, ⟨c, hc, rfl⟩, hacc⟩ => ⟨c, hc, hacc⟩,
            fun ⟨c, hc, hacc⟩ => ⟨π⁻¹ • c, ⟨c, hc, rfl⟩, hacc⟩⟩ }

/-- For a register automaton `A` with finite control over infinitely many equality atoms and any
bound `M`, the truncated powerset automaton on `w` either returns exactly the configurations `A`
reaches on `w` or overflows. In the latter case some word reaches more than `M` configurations. -/
private theorem eval_truncatedPowersetDA {Atom S Q : Type*} [Infinite Atom] [Finite Q] {r : ℕ}
    (A : RegisterAutomaton (eqStructure Atom) S Q r) (M : ℕ) (w : List (S × Atom)) :
    (∃ X, (truncatedPowersetDA A M).eval w = some X ∧
      (X.1 : Set (Config Q Atom r)) = A.reachable w) ∨
    (truncatedPowersetDA A M).eval w = none ∧ ∃ v, M < Nat.card (A.reachable v) := by
  classical
  have htrunc (Y : Finset (Config Q Atom r)) (v) (hY : (Y : Set (Config Q Atom r)) = A.reachable v)
      (s : TruncState Q Atom r M) (hs : s = if h : Y.card ≤ M then some ⟨Y, h⟩ else none) :
      (∃ X, s = some X ∧ (X.1 : Set (Config Q Atom r)) = A.reachable v) ∨
        s = none ∧ ∃ v, M < Nat.card (A.reachable v) := by
    split_ifs at hs with h
    · exact .inl ⟨_, hs, hY⟩
    · exact .inr ⟨hs, v, by rw [← hY, Nat.card_coe_set_eq, Set.ncard_coe_finset]; omega⟩
  induction w using List.reverseRecOn with
  | nil =>
    refine htrunc _ [] ?_ _ rfl
    ext c
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      RegisterAutomaton.reachable, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨q₀, hq₀, rfl⟩
      exact ⟨q₀, hq₀, .nil _⟩
    · rintro ⟨q₀, hq₀, hr⟩
      cases hr
      exact ⟨q₀, hq₀, rfl⟩
  | append_singleton w p ih =>
    rw [DFA.eval_append_singleton]
    obtain ⟨X, hX, hXw⟩ | ⟨hw, hv⟩ := ih
    · rw [hX]
      refine htrunc _ _ ?_ _ rfl
      ext c'
      simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
        Set.Finite.mem_toFinset, RegisterAutomaton.reachable, Set.mem_ofPred_eq,
        RegisterAutomaton.run_append_iff]
      constructor
      · rintro ⟨c, hcX, t, ⟨ht, hsrc, hlab, hguard⟩, rfl⟩
        obtain ⟨q₀, hq₀, hr⟩ := hXw ▸ Finset.mem_coe.mpr hcX
        exact ⟨q₀, hq₀, c, hr, .cons ⟨t, ht, hsrc, hlab, rfl, hguard, rfl⟩ (.nil _)⟩
      · rintro ⟨q₀, hq₀, c, hr, hlast⟩
        cases hlast with
        | cons hs hnil =>
          cases hnil
          obtain ⟨t, ht, hsrc, hlab, hdst, hguard, hregs⟩ := hs
          have hcX : c ∈ X.1 := Finset.mem_coe.mp (hXw.symm ▸ ⟨q₀, hq₀, hr⟩)
          exact ⟨c, hcX, t, ⟨ht, hsrc, hlab, hguard⟩, Config.ext hdst hregs.symm⟩
    · exact .inr ⟨by rw [hw]; rfl, hv⟩

/-- **Section 7 (Theorem 4 reduction):** for any equality-atom NRA `A` and bound `M`, the truncated
powerset automaton `truncatedPowersetDA A M` accepts a sublanguage of `L(A)`. -/
theorem truncatedPowersetDA_accepts_subset {Atom S Q : Type*} [Infinite Atom] [Finite Q] {r : ℕ}
    (A : RegisterAutomaton (eqStructure Atom) S Q r) (M : ℕ) :
    (truncatedPowersetDA A M).accepts ≤ A.language := by
  intro w hw
  have hw' : (truncatedPowersetDA A M).eval w ∈ (truncatedPowersetDA A M).accept := hw
  obtain ⟨X, hX, hXw⟩ | ⟨h, -⟩ := eval_truncatedPowersetDA A M w
  · rw [hX] at hw'
    obtain ⟨c, hcX, hacc⟩ := hw'
    exact ⟨c, hXw ▸ Finset.mem_coe.mpr hcX, hacc⟩
  · rw [h] at hw'
    exact hw'.elim

/-- Universality equivalence between a URA with nonempty configurations and its truncated powerset
automaton (Section 7 of Klin, Lasota, and Toruńczyk, FoSSaCS 2021). -/
theorem truncatedPowersetDA_universal_iff {Atom S Q : Type*} [Infinite Atom] [Finite Q] {r : ℕ}
    (A : RegisterAutomaton (eqStructure Atom) S Q r)
    (hURA : A.IsUnambiguous)
    (hNonempty : ∀ w, ∀ c ∈ A.reachable w, (A.configLang c : Set (List (S × Atom))).Nonempty) :
    let M := partitionSizeBound (Nat.card Q * (r + 1) ^ r) r
    A.language = Set.univ ↔ (truncatedPowersetDA A M).accepts = Set.univ := by
  intro M
  refine ⟨fun hUniv => Set.eq_univ_of_forall fun w => ?_,
    fun h => Set.eq_univ_of_subset (truncatedPowersetDA_accepts_subset A M) h⟩
  obtain ⟨X, hX, hXw⟩ | ⟨-, v, hv⟩ := eval_truncatedPowersetDA A M w
  · obtain ⟨c, hcA, hacc⟩ : w ∈ A.language := hUniv ▸ Set.mem_univ w
    change (truncatedPowersetDA A M).eval w ∈ (truncatedPowersetDA A M).accept
    rw [hX]
    exact ⟨c, Finset.mem_coe.mp (hXw.symm ▸ hcA), hacc⟩
  · exact absurd (ura_reachable_card_le A hURA hNonempty hUniv v) (not_le.mpr hv)

end URA

end Cslib.Automata.Register
