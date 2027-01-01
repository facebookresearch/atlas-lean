/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.MachineLearning.PACLearning.Defs
public import CSLibExt.Computability.Decidability.Enumerators

/-!
# Computable families of binary hypothesis classes

One enumeration of tagged codes describes the entire family. At any step the
enumerator for an individual class may print nothing, even if more codes follow.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.PACLearning

open Nat.Partrec (Code)
open Cslib.Decidability

-- A blank slot repeats one known output. Every original slot is still visited.
private theorem taggedStream {α : Type*} [Primcodable α] {t : ℕ → ℕ → Option α}
    (ht : Computable₂ t) {n : ℕ} {a : α} (ha : t 0 n = some a) :
    ∃ s : ℕ → ℕ × α, Computable s ∧
      ∀ j b, (∃ m, t j m = some b) ↔ ∃ k, s k = (j, b) := by
  let tag := fun p : ℕ × ℕ => ((t p.1 p.2).map (Prod.mk p.1)).getD (0, a)
  have hc : Computable tag :=
    (Computable.option_map (g := fun (p : ℕ × ℕ) (b : α) => (p.1, b)) ht
      ((Computable.fst.comp Computable.fst).pair Computable.snd)).option_getD
        (Computable.const (0, a))
  refine ⟨fun k => tag k.unpair, hc.comp Computable.unpair, fun j b => ⟨?_, ?_⟩⟩
  · rintro ⟨m, hm⟩
    exact ⟨Nat.pair j m, by simp [tag, hm]⟩
  · rintro ⟨k, h⟩
    change tag k.unpair = (j, b) at h
    generalize k.unpair = p at h
    cases he : t p.1 p.2 with
    | none =>
      obtain ⟨rfl, rfl⟩ : (0 : ℕ) = j ∧ a = b := by simpa [tag, he] using h
      exact ⟨n, ha⟩
    | some v =>
      obtain ⟨rfl, rfl⟩ : p.1 = j ∧ v = b := by simpa [tag, he] using h
      exact ⟨p.2, he⟩

/-- Program `c` halts on every natural input `x` and returns the bit `f x`,
encoded as zero for false and one for true. -/
def ComputesBinary (c : Code) (f : ℕ → Bool) : Prop :=
  ∀ x, Encodable.encode (f x) ∈ c.eval x

/-- A Boolean hypothesis on the naturals is computable precisely when one
program computes all its bits, using `Nat.Partrec.Code.exists_code` on its encoding. -/
theorem computable_iff_exists_computesBinary (f : ℕ → Bool) :
    Computable f ↔ ∃ c, ComputesBinary c f := by
  rw [← Computable.encode_iff]
  change Partrec (fun x => Part.some (Encodable.encode (f x))) ↔ _
  refine (Partrec.nat_iff.trans Code.exists_code).trans ?_
  exact exists_congr fun _ => ⟨fun h x => Part.eq_some_iff.mp (congrFun h x),
    fun h => funext fun x => Part.eq_some_iff.mpr (h x)⟩

private theorem ComputesBinary.unique {c : Code} {f g : ℕ → Bool}
    (hf : ComputesBinary c f) (hg : ComputesBinary c g) : f = g :=
  funext fun x => Encodable.encode_injective (Part.mem_unique (hf x) (hg x))

/-- A numbering of the entire base class with a computable assignment of total
binary programs to codes. Different codes may give the same hypothesis. -/
structure HypothesisDecoder (base : ConceptClass ℕ Bool) where
  /-- The hypothesis assigned to each natural number. -/
  decode : ℕ → ℕ → Bool
  /-- The decoded hypotheses are exactly the base class. -/
  range_eq : Set.range decode = base
  /-- A program for each code. -/
  index : ℕ → Code
  /-- One algorithm produces the programs. -/
  computable_index : Computable index
  /-- Every program returns the decoded hypothesis's bit at every input. -/
  computes : ∀ e, ComputesBinary (index e) (decode e)

variable {base : ConceptClass ℕ Bool}

/-- A computable family consists of nonempty subclasses of the given base.
For each class number, decoding the corresponding row of a single computably
enumerable relation under `D` gives exactly that class.

Source: [Tom F. Sterkenburg, *On characterizations of learnability with computable learners*
(arXiv v2, §2.3, p. 5 and §4.1, p. 9)][sterkenburg2022computable] (not read; unverified) -/
def IsComputableFamily (D : HypothesisDecoder base) (H : ℕ → ConceptClass ℕ Bool) : Prop :=
  (∀ j, (H j).Nonempty ∧ H j ⊆ base) ∧
  ∃ E : ℕ × ℕ → Prop, REPred E ∧
    ∀ j f, f ∈ H j ↔ ∃ e, E (j, e) ∧ D.decode e = f

/-- For a fixed decoder, a computable family is equivalently a sequence of nonempty
subclasses enumerated by one algorithm taking a class number and a step number.
A step may be blank. No last step or membership test is required. -/
theorem isComputableFamily_iff_uniform (D : HypothesisDecoder base)
    (H : ℕ → ConceptClass ℕ Bool) :
    IsComputableFamily D H ↔ (∀ j, (H j).Nonempty ∧ H j ⊆ base) ∧
      ∃ t : ℕ → ℕ → Option ℕ, Computable₂ t ∧
        ∀ j f, f ∈ H j ↔ ∃ n e, t j n = some e ∧ D.decode e = f := by
  constructor
  · rintro ⟨hne, E, hE, hH⟩
    obtain ⟨s, hs, hlist⟩ := (tm2Recognizable_iff_rePred.mpr hE).exists_enumerator
    let pick := fun j (p : ℕ × ℕ) => if p.1 = j then some p.2 else none
    have hp : Computable₂ pick := by
      have h : Computable₂ fun j (p : ℕ × ℕ) => decide (p.1 = j) :=
        Primrec.eq.decide.to_comp.comp (Computable.fst.comp Computable.snd) Computable.fst
      simpa [pick, Computable₂, Function.uncurry] using Computable.cond h
        (Computable.option_some.comp (Computable.snd.comp Computable.snd))
        (Computable.const none)
    refine ⟨hne, fun j n => (s n).bind (pick j), (hs.comp Computable.snd).option_bind
      (hp.comp (Computable.fst.comp Computable.fst) Computable.snd), fun j f => ?_⟩
    rw [hH]
    constructor
    · rintro ⟨e, he, rfl⟩
      obtain ⟨n, hn⟩ := (hlist _).mp he
      exact ⟨n, e, by simp [hn, pick], rfl⟩
    · rintro ⟨n, e, h, rfl⟩
      obtain ⟨⟨i, a⟩, hs', hp'⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨rfl, rfl⟩ : i = j ∧ a = e := by simpa [pick] using hp'
      exact ⟨a, (hlist _).mpr ⟨n, hs'⟩, rfl⟩
  · rintro ⟨hne, t, ht, hH⟩
    obtain ⟨f, hf⟩ := (hne 0).1
    obtain ⟨n, e, he, -⟩ := (hH 0 f).mp hf
    obtain ⟨s, hs, hlist⟩ := taggedStream ht he
    have hr : REPred (fun p => p ∈ Set.range s) :=
      tm2Recognizable_iff_rePred.mp <| tm2Recognizable_of_enumerates
        (Computable.option_some.comp hs) (fun p => by simp [Set.mem_range])
    refine ⟨hne, _, hr, fun j g => ?_⟩
    rw [hH]
    constructor
    · rintro ⟨m, a, ha, rfl⟩
      exact ⟨a, (hlist j a).mp ⟨m, ha⟩, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨m, hm⟩ := (hlist j a).mpr ha
      exact ⟨m, a, hm, rfl⟩

/-- One algorithm lists programs by class and step. Every emitted program
computes a total binary hypothesis, and those for each class represent
exactly its members. Each class is nonempty. -/
def HasUniformProgramEnumeration (H : ℕ → ConceptClass ℕ Bool) : Prop :=
  (∀ j, (H j).Nonempty) ∧
  ∃ t : ℕ → ℕ → Option Code, Computable₂ t ∧
    (∀ j n c, t j n = some c → ∃ f, ComputesBinary c f) ∧
    ∀ j f, f ∈ H j ↔ ∃ n c, t j n = some c ∧ ComputesBinary c f

/-- A computable family admits uniform program lists even if the base contains
hypotheses outside the union of the classes. -/
theorem IsComputableFamily.hasUniformProgramEnumeration {D : HypothesisDecoder base}
    {H : ℕ → ConceptClass ℕ Bool} (hD : IsComputableFamily D H) :
    HasUniformProgramEnumeration H := by
  obtain ⟨hne, t, ht, hH⟩ := (isComputableFamily_iff_uniform D H).mp hD
  refine ⟨fun j => (hne j).1, fun j n => (t j n).map D.index,
    Computable.option_map ht (D.computable_index.comp Computable.snd), ?_, ?_⟩
  · intro j n c h
    obtain ⟨e, -, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_, D.computes e⟩
  · intro j f
    rw [hH]
    constructor
    · rintro ⟨n, e, he, rfl⟩
      exact ⟨n, D.index e, by simp [he], D.computes e⟩
    · rintro ⟨n, c, hc, hf⟩
      obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hc
      exact ⟨n, e, he, (D.computes e).unique hf⟩

/-- Uniform enumeration of total binary programs is equivalent to computability
of the family with some common decoder onto the union of its classes. -/
theorem hasUniformProgramEnumeration_iff (H : ℕ → ConceptClass ℕ Bool) :
    HasUniformProgramEnumeration H ↔
      ∃ D : HypothesisDecoder (⋃ j, H j), IsComputableFamily D H := by
  constructor
  · rintro ⟨hne, t, ht, total, hH⟩
    obtain ⟨g, hg⟩ := hne 0
    obtain ⟨n, c, hc, -⟩ := (hH 0 g).mp hg
    obtain ⟨s, hs, hlist⟩ := taggedStream ht hc
    -- A code is a position in the tagged stream, including its repeated entries.
    have hall (k : ℕ) : ∃ f, ComputesBinary (s k).2 f := by
      obtain ⟨m, hm⟩ := (hlist (s k).1 (s k).2).mpr ⟨k, rfl⟩
      exact total _ m _ hm
    choose decode hd using hall
    have hmem (j : ℕ) (f : ℕ → Bool) :
        f ∈ H j ↔ ∃ k, (s k).1 = j ∧ decode k = f := by
      rw [hH]
      constructor
      · rintro ⟨m, b, hb, hbf⟩
        obtain ⟨k, hk⟩ := (hlist j b).mp ⟨m, hb⟩
        exact ⟨k, by rw [hk], (hd k).unique (by simpa [hk] using hbf)⟩
      · rintro ⟨k, rfl, rfl⟩
        obtain ⟨m, hm⟩ := (hlist (s k).1 (s k).2).mpr ⟨k, rfl⟩
        exact ⟨m, _, hm, hd k⟩
    have hcover : Set.range decode = ⋃ j, H j := by
      ext f
      simp only [Set.mem_range, Set.mem_iUnion, hmem]
      exact ⟨fun ⟨k, hk⟩ => ⟨_, k, rfl, hk⟩, fun ⟨_, k, _, hk⟩ => ⟨k, hk⟩⟩
    let D : HypothesisDecoder (⋃ j, H j) :=
      ⟨decode, hcover, fun k => (s k).2, Computable.snd.comp hs, hd⟩
    refine ⟨D, fun j => ⟨hne j, Set.subset_iUnion H j⟩, fun p => (s p.2).1 = p.1,
      ComputablePred.to_re ?_, hmem⟩
    exact computablePred_iff_computable_decide.mpr
      (Primrec.eq.decide.to_comp.comp (Computable.fst.comp (hs.comp Computable.snd))
        Computable.fst)
  · rintro ⟨D, hD⟩
    exact hD.hasUniformProgramEnumeration

end Cslib.MachineLearning.PACLearning
