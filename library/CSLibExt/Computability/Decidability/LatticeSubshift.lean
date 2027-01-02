/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.Basic
public import Mathlib.Dynamics.SymbolicDynamics.Basic
public import Mathlib.Computability.Primrec.List
import CSLibExt.Computability.Decidability.Regular
import MathlibExt.Computability.RE
import Mathlib.Topology.Separation.Hausdorff

/-!
# Subshifts on integer lattices

Patterns have finite domains, so no default letter is needed, even for the empty alphabet.
For a letter projection of a shift of finite type, a forbidden output pattern has a finite
certificate: finitely many translates of the local rules already preclude any lift. Compactness
gives the certificate and a finite search over words verifies it.

## References

* [A. Callard and B. Hellouin de Menibus, *The Aperiodic Domino Problem in Higher Dimension*
  (Definitions 1–3, arXiv:2202.07377v1) (not read; unverified)][callard2022aperiodic].
-/

@[expose] public section

namespace SymbolicDynamics.Lattice

open Set Cslib.Decidability

/-- Sites of the integer lattice in dimension `d`. We allow dimension zero as well. -/
abbrev Site (d : ℕ) := Fin d → ℤ

/-- A configuration assigns one letter to every lattice site. -/
abbrev Config (d : ℕ) (A : Type) := Site d → A

/-- A pattern assigns a letter to each point of a finite domain. -/
structure Pattern (d : ℕ) (A : Type) where
  /-- The positions where the pattern specifies a letter. -/
  domain : Finset (Site d)
  /-- The prescribed letters. -/
  letter : domain → A

variable {d : ℕ} {A B : Type}

/-- The pattern occurs with origin `i` if all translated letters agree. -/
def Pattern.AppearsAt (p : Pattern d A) (x : Config d A) (i : Site d) : Prop :=
  ∀ j : p.domain, x (i + j.val) = p.letter j

/-- A pattern appears if some translate agrees with the configuration on its domain. -/
def Pattern.Appears (p : Pattern d A) (x : Config d A) : Prop := ∃ i, p.AppearsAt x i

/-- The configurations omitting every translate of each member of `F`. -/
def avoiding (F : Set (Pattern d A)) : Set (Config d A) :=
  {x | ∀ p ∈ F, ∀ i, ¬ p.AppearsAt x i}

/-- Membership in a shift presented by `F` means no pattern in `F` appears. -/
theorem mem_avoiding_iff {x : Config d A} {F : Set (Pattern d A)} :
    x ∈ avoiding F ↔ ∀ p ∈ F, ¬ p.Appears x := by
  simp only [avoiding, mem_ofPred_eq, Pattern.Appears, not_exists]

/-- A subshift is specified by forbidding a family of patterns.

Source: [A. Callard and B. Hellouin de Menibus, *The Aperiodic Domino Problem in Higher Dimension*
(Definitions 1–3, arXiv:2202.07377v1) (not read; unverified)][callard2022aperiodic]. -/
def IsSubshift (X : Set (Config d A)) : Prop := ∃ F, X = avoiding F

/-- A shift of finite type admits a finite forbidden family.

Source: [A. Callard and B. Hellouin de Menibus, *The Aperiodic Domino Problem in Higher Dimension*
(Definitions 1–3, arXiv:2202.07377v1) (not read; unverified)][callard2022aperiodic]. -/
def IsSFT (X : Set (Config d A)) : Prop := ∃ F : Finset (Pattern d A), X = avoiding ↑F

/-- A sofic shift is a letterwise image of a shift of finite type over a finite alphabet.

Source: [A. Callard and B. Hellouin de Menibus, *The Aperiodic Domino Problem in Higher Dimension*
(Definitions 1–3, arXiv:2202.07377v1) (not read; unverified)][callard2022aperiodic]. -/
def IsSofic (X : Set (Config d A)) : Prop :=
  ∃ (B : Type) (_ : Finite B) (Y : Set (Config d B)) (π : B → A),
    IsSFT Y ∧ X = (fun y => π ∘ y) '' Y

/-- A list giving the graph of the pattern, with one entry per site. -/
noncomputable def Pattern.entries (p : Pattern d A) : List (Site d × A) :=
  p.domain.attach.toList.map fun j => (j.val, p.letter j)

/-- Effectivity means that a machine recognises a set of lists presenting the forbidden
patterns. A list presents a pattern precisely when it lists its graph, in any order and with
repetitions allowed. Inconsistent lists present nothing. Only the alphabet's primitive recursive
coding is chosen; the lattice, pair and list encodings are fixed.

Source: [A. Callard and B. Hellouin de Menibus, *The Aperiodic Domino Problem in Higher Dimension*
(Definitions 1–3, arXiv:2202.07377v1) (not read; unverified)][callard2022aperiodic]. -/
def IsEffective (X : Set (Config d A)) : Prop :=
  ∃ (_ : Primcodable A) (L : Set (List (Site d × A))), TM2Recognizable (· ∈ L) ∧
    X = avoiding {p | ∃ w ∈ L, ∀ z, z ∈ w ↔ z ∈ p.entries}

/-- The vector `p` is broken at `i` when displacement by `p` changes the letter there. -/
def BrokenAt (x : Config d A) (p i : Site d) : Prop := x (i + p) ≠ x i

/-- Strong aperiodicity requires a break for every nonzero displacement. We explicitly
exclude zero, which cannot be broken at any site.

Source: [A. Callard and B. Hellouin de Menibus, *The Aperiodic Domino Problem in Higher Dimension*
(Definition 1, arXiv:2202.07377v1) (not read; unverified)][callard2022aperiodic]. -/
def IsStronglyAperiodic (x : Config d A) : Prop := ∀ p ≠ 0, ∃ i, BrokenAt x p i

/-- Strong aperiodicity is equivalent to the absence of a nonzero shift fixing `x`.
The shift by `p` reads the original letter at `i - p` at position `i`. -/
theorem isStronglyAperiodic_iff (x : Config d A) :
    IsStronglyAperiodic x ↔ ∀ p ≠ 0, FullShift.shift (-p) x ≠ x := by
  apply forall_congr'
  intro p
  apply forall_congr'
  intro _
  constructor
  · rintro ⟨i, hi⟩ he
    exact hi (by simpa [add_comm] using (congrFun he (i + p)).symm)
  · intro h
    by_contra! hn
    apply h
    funext i
    simpa [add_comm] using (not_not.mp (hn (-p + i))).symm

/-- The identity on a finite alphabet exhibits every shift of finite type as sofic. -/
theorem IsSFT.isSofic [Finite A] {X : Set (Config d A)} (h : IsSFT X) : IsSofic X :=
  ⟨A, inferInstance, X, id, h, (image_id X).symm⟩

private theorem entries_iff (p : Pattern d A) (x : Config d A) (i : Site d) :
    (∀ z ∈ p.entries, x (i + z.1) = z.2) ↔ p.AppearsAt x i := by
  constructor
  · intro h j
    exact h (j.val, p.letter j) (List.mem_map.mpr ⟨j, by simp, rfl⟩)
  · intro h z hz
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hz
    exact h j

section Topology

private theorem open_occurrence [TopologicalSpace A] [DiscreteTopology A]
    (p : Pattern d A) (i : Site d) : IsOpen {x | p.AppearsAt x i} := by
  simp only [Pattern.AppearsAt, ofPred_forall]
  apply isOpen_iInter_of_finite
  intro j
  have h : Continuous (fun x : Config d A => x (i + j.val)) := continuous_apply _
  exact h.isOpen_preimage {p.letter j} (isOpen_discrete _)

private theorem closed_avoid [TopologicalSpace A] [DiscreteTopology A]
    (F : Set (Pattern d A)) : IsClosed (avoiding F) := by
  simp only [avoiding, ofPred_forall]
  exact isClosed_iInter fun p => isClosed_iInter fun _ => isClosed_iInter fun i =>
    (open_occurrence p i).isClosed_compl

private theorem shift_avoid (F : Set (Pattern d A)) (t : Site d) :
    MapsTo (FullShift.shift t) (avoiding F) (avoiding F) := by
  intro x hx p hp i hi
  exact hx p hp (t + i) fun j => by simpa [add_assoc] using hi j

private theorem eq_avoiding_absent [TopologicalSpace A] {X : Set (Config d A)} (hc : IsClosed X)
    (hs : ∀ t, MapsTo (FullShift.shift (-t)) X X) :
    X = avoiding {p | ∀ x ∈ X, ¬ p.AppearsAt x 0} := by
  ext x
  constructor
  · intro hx p hp i hi
    apply hp _ (hs (-i) hx)
    intro j
    simpa using hi j
  · intro hx
    by_contra hn
    obtain ⟨D, U, hU, hsub⟩ := isOpen_pi_iff.mp hc.isOpen_compl x hn
    let p : Pattern d A := ⟨D, fun j => x j.val⟩
    refine hx p ?_ 0 (fun j => by simp [p])
    intro y hy h
    apply hsub _ hy
    intro j hj
    have hj' : y j = x j := by simpa [p] using h ⟨j, hj⟩
    rw [hj']
    exact (hU j hj).2

/-- Over a discrete alphabet, being given by forbidden patterns is equivalent to being
closed in the product topology and invariant under all shifts `x i ↦ x (i - t)`. -/
theorem isSubshift_iff [TopologicalSpace A] [DiscreteTopology A] (X : Set (Config d A)) :
    IsSubshift X ↔
    IsClosed X ∧ ∀ t, MapsTo (FullShift.shift (-t)) X X := by
  constructor
  · rintro ⟨F, rfl⟩
    exact ⟨closed_avoid F, fun t => shift_avoid F (-t)⟩
  · rintro ⟨hc, hs⟩
    exact ⟨_, eq_avoiding_absent hc hs⟩

end Topology

section Certificate

open Cslib.Automata.EncodedDFA Encodable

-- The integer encoding interleaves nonnegative and negative integers.
private theorem primrec_int_add : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  have even : PrimrecPred (fun z : ℤ => encode z % 2 = 0) :=
    Primrec.eq.comp (Primrec.nat_mod.comp Primrec.encode (.const 2)) (.const 0)
  have half : Primrec (fun z : ℤ => encode z / 2) :=
    Primrec.nat_div.comp Primrec.encode (.const 2)
  have pos : Primrec (fun z : ℤ => z.toNat) := by
    refine (Primrec.ite even half (.const 0)).of_eq fun z => ?_
    cases z with
    | ofNat n =>
      change (if 2 * n % 2 = 0 then 2 * n / 2 else 0) = n
      split <;> omega
    | negSucc n =>
      change (if (2 * n + 1) % 2 = 0 then (2 * n + 1) / 2 else 0) = 0
      split <;> omega
  have neg : Primrec (fun z : ℤ => (-z).toNat) := by
    refine (Primrec.ite even (.const 0) (Primrec.succ.comp half)).of_eq fun z => ?_
    cases z with
    | ofNat n =>
      change (if 2 * n % 2 = 0 then 0 else 2 * n / 2 + 1) = (-(n : ℤ)).toNat
      split <;> omega
    | negSucc n =>
      change (if (2 * n + 1) % 2 = 0 then 0 else (2 * n + 1) / 2 + 1) = n + 1
      split <;> omega
  have hp := Primrec.nat_add.comp (pos.comp (Primrec.fst (β := ℤ))) (pos.comp Primrec.snd)
  have hn := Primrec.nat_add.comp (neg.comp (Primrec.fst (β := ℤ))) (neg.comp Primrec.snd)
  apply Primrec₂.encode_iff.mp
  refine (Primrec.ite (Primrec.nat_le.comp hn hp)
    (Primrec.nat_double.comp (Primrec.nat_sub.comp hp hn))
    (Primrec.pred.comp (Primrec.nat_double.comp (Primrec.nat_sub.comp hn hp)))).to₂.of_eq
      fun a b => ?_
  cases h : a + b with
  | ofNat n =>
    change _ = 2 * n
    change a + b = (n : ℤ) at h
    dsimp
    split <;> omega
  | negSucc n =>
    change _ = 2 * n + 1
    dsimp
    split <;> omega

private theorem primrec_site_add : Primrec₂ ((· + ·) : Site d → Site d → Site d) := by
  apply Primrec₂.mk
  apply Primrec.fin_curry.mpr
  exact primrec_int_add.comp (Primrec.fin_app.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
    (Primrec.fin_app.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)

-- With a list of origins `s`, these are all the sites consulted by the finite test.
private def sites (F : List (List (Site d × B))) (w : List (Site d × A)) (s : List (Site d)) :
    List (Site d) :=
  w.map Prod.fst ++ s.flatMap fun i => F.flatMap fun q => q.map fun z => i + z.1

private theorem primrec_sites [Primcodable A] [Primcodable B] (F : List (List (Site d × B))) :
    Primrec₂ (sites (A := A) F) := by
  apply Primrec₂.mk
  apply Primrec.list_append.comp
  · exact Primrec.list_map Primrec.fst (Primrec.fst.comp Primrec.snd).to₂
  · apply Primrec.list_flatMap Primrec.snd
    apply Primrec₂.mk
    apply Primrec.list_flatMap (Primrec.const F)
    apply Primrec₂.mk
    apply Primrec.list_map Primrec.snd
    exact (primrec_site_add.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.fst.comp Primrec.snd)).to₂

private def fails [DecidableEq A] [DecidableEq B] (π : B → A) (F : List (List (Site d × B)))
    (w : List (Site d × A)) (s : List (Site d)) (y : Config d B) : Bool :=
  (w.any fun z => !(π (y z.1) == z.2)) ||
    s.any fun i => F.any fun q => q.all fun z => y (i + z.1) == z.2

private def check [DecidableEq A] [DecidableEq B] [FinEnum B] (b : B) (π : B → A)
    (F : List (List (Site d × B))) (w : List (Site d × A)) (s : List (Site d)) : Bool :=
  let u := sites F w s
  (wordsOfLength u.length).all fun v => fails π F w s (fun i => v.getD (u.idxOf i) b)

private theorem primrec_check [Primcodable A] [Primcodable B] [DecidableEq A] [DecidableEq B]
    [FinEnum B] [Finite B] (b : B) (π : B → A) (F : List (List (Site d × B))) :
    Primrec₂ (check b π F) := by
  have hu : Primrec fun a : List (Site d × A) × List (Site d) => sites F a.1 a.2 :=
    primrec_sites F
  have read : Primrec₂ fun (a : (List (Site d × A) × List (Site d)) × List B) (i : Site d) =>
      a.2.getD ((sites F a.1.1 a.1.2).idxOf i) b :=
    (Primrec.list_getD b).comp (Primrec.snd.comp Primrec.fst)
      (Primrec.list_idxOf.comp Primrec.snd (hu.comp (Primrec.fst.comp Primrec.fst)))
  apply Primrec₂.mk
  apply Primrec.list_all (primrec_wordsOfLength.comp (Primrec.list_length.comp hu))
  apply Primrec₂.mk
  apply Primrec.or.comp
  · apply Primrec.list_any (Primrec.fst.comp Primrec.fst)
    exact (Primrec.not.comp (Primrec.beq.comp ((Primrec.dom_finite π).comp
      (read.comp Primrec.fst (Primrec.fst.comp Primrec.snd))) (Primrec.snd.comp Primrec.snd))).to₂
  · apply Primrec.list_any (Primrec.snd.comp Primrec.fst)
    apply Primrec₂.mk
    apply Primrec.list_any (Primrec.const F)
    apply Primrec₂.mk
    apply Primrec.list_all Primrec.snd
    apply Primrec₂.mk
    exact Primrec.beq.comp (read.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (primrec_site_add.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.fst.comp Primrec.snd))) (Primrec.snd.comp Primrec.snd)

-- Checking all words is enough: for each actual configuration take its restriction to
-- the listed sites. Conversely, even an inconsistent word yields a configuration by using
-- the first occurrence at each site and `b` outside the list.
private theorem check_iff [DecidableEq A] [DecidableEq B] [FinEnum B] (b : B) (π : B → A)
    (F : List (List (Site d × B))) (w : List (Site d × A)) (s : List (Site d)) :
    check b π F w s = true ↔ ∀ y : Config d B, fails π F w s y = true := by
  unfold check
  rw [List.all_eq_true]
  refine ⟨fun h y => ?_, fun h _ _ => h _⟩
  let u := sites F w s
  have er (i : Site d) (hi : i ∈ u) : (u.map y).getD (u.idxOf i) b = y i := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_idxOf hi]
    rfl
  have hv := h (u.map y) (mem_wordsOfLength.mpr (by simp [u]))
  simp only [fails, Bool.or_eq_true, List.any_eq_true, List.all_eq_true] at hv ⊢
  rcases hv with ⟨z, hz, he⟩ | ⟨i, hi, q, hq, he⟩
  · refine Or.inl ⟨z, hz, ?_⟩
    rw [← er z.1 (List.mem_append_left _ (List.mem_map_of_mem hz))]
    exact he
  · refine Or.inr ⟨i, hi, q, hq, fun z hz => ?_⟩
    have hz' : i + z.1 ∈ u := List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨i, hi, List.mem_flatMap.mpr ⟨q, hq, List.mem_map_of_mem hz⟩⟩)
    rw [← er _ hz']
    exact he z hz

private def Excluded (π : B → A) (F : Finset (Pattern d B)) (w : List (Site d × A)) : Prop :=
  ∀ y ∈ avoiding (↑F : Set (Pattern d B)), ¬ ∀ z ∈ w, π (y z.1) = z.2

private theorem fails_iff [DecidableEq A] [DecidableEq B] (π : B → A)
    (F : Finset (Pattern d B)) (w : List (Site d × A)) (s : List (Site d)) (y : Config d B) :
    fails π (F.toList.map Pattern.entries) w s y = true ↔
      (∀ z ∈ w, π (y z.1) = z.2) → ∃ i ∈ s, ∃ p ∈ F, p.AppearsAt y i := by
  rw [imp_iff_not_or]
  simp only [fails, Bool.or_eq_true, List.any_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
    List.all_eq_true, beq_iff_eq, not_forall, exists_prop]
  apply or_congr Iff.rfl
  refine exists_congr fun i => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨q, hq, h⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    exact ⟨p, Finset.mem_toList.mp hp, (entries_iff p y i).mp h⟩
  · rintro ⟨p, hp, h⟩
    exact ⟨_, List.mem_map_of_mem (Finset.mem_toList.mpr hp), (entries_iff p y i).mpr h⟩

private theorem excluded_iff [Finite B] [DecidableEq A] [DecidableEq B] [FinEnum B]
    (b : B) (π : B → A) (F : Finset (Pattern d B)) (w : List (Site d × A)) :
    Excluded π F w ↔ ∃ s, check b π (F.toList.map Pattern.entries) w s = true := by
  let _ : TopologicalSpace B := ⊥
  let _ : DiscreteTopology B := ⟨rfl⟩
  simp only [check_iff, fails_iff]
  constructor
  · intro h
    let C : Set (Config d B) := {y | ∀ z ∈ w, π (y z.1) = z.2}
    have hc : IsClosed C := by
      simp only [C, ofPred_forall]
      apply isClosed_iInter
      intro z
      apply isClosed_iInter
      intro _
      have he : Continuous (fun y : Config d B => y z.1) := continuous_apply _
      exact (isClosed_discrete {a | π a = z.2}).preimage he
    let U (i : Site d) := ⋃ p ∈ (↑F : Set (Pattern d B)), {y | p.AppearsAt y i}
    have ho (i) : IsOpen (U i) := isOpen_biUnion fun p _ => open_occurrence p i
    have cover : C ⊆ ⋃ i, U i := by
      intro y hy
      by_contra hn
      exact h y (fun p hp i hi => hn (mem_iUnion.mpr ⟨i, mem_iUnion₂.mpr ⟨p, hp, hi⟩⟩)) hy
    obtain ⟨s, hs⟩ := hc.isCompact.elim_finite_subcover U ho cover
    refine ⟨s.toList, fun y hy => ?_⟩
    obtain ⟨i, hi, hu⟩ := mem_iUnion₂.mp (hs hy)
    obtain ⟨p, hp, he⟩ := mem_iUnion₂.mp hu
    exact ⟨i, Finset.mem_toList.mpr hi, p, hp, he⟩
  · rintro ⟨s, h⟩ y hy hw
    obtain ⟨i, _, p, hp, hi⟩ := h y hw
    exact hy p hp i hi

private theorem recognizable_excluded [Primcodable A] [Finite B] (π : B → A)
    (F : Finset (Pattern d B)) : TM2Recognizable (Excluded π F) := by
  classical
  rw [tm2Recognizable_iff_rePred]
  rcases isEmpty_or_nonempty B with h | hb
  · apply ComputablePred.to_re
    apply computablePred_of_primrec_bool (Primrec.const true)
    exact fun _ => ⟨fun _ y => isEmptyElim (y 0), fun _ => rfl⟩
  obtain ⟨b⟩ := hb
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin B
  let _ : Primcodable B := Primcodable.ofEquiv _ e
  let _ : FinEnum B := FinEnum.ofEquiv _ e
  let t (a : List (Site d × A) × List (Site d)) :=
    check b π (F.toList.map Pattern.entries) a.1 a.2
  have hr : Primrec t := primrec_check b π (F.toList.map Pattern.entries)
  have ht : ComputablePred (fun a => t a = true) :=
    computablePred_of_primrec_bool hr (fun _ => Iff.rfl)
  exact (MetaMathlibExt.REPred.exists (R := fun w s => t (w, s) = true) ht.to_re).of_eq
    fun w => (excluded_iff b π F w).symm

end Certificate

/-- A sofic shift over a finite alphabet is effective. The recognised codes describe all
patterns that have no lift through the letter map to the presenting shift of finite type.
This includes the case of an empty presenting alphabet. -/
theorem IsSofic.isEffective [Finite A] {X : Set (Config d A)} (h : IsSofic X) :
    IsEffective X := by
  obtain ⟨B, hB, Y, π, ⟨F, rfl⟩, rfl⟩ := h
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin A
  let _ : Primcodable A := Primcodable.ofEquiv _ e
  refine ⟨inferInstance, {w | Excluded π F w}, recognizable_excluded π F, ?_⟩
  let _ : TopologicalSpace B := ⊥
  let _ : DiscreteTopology B := ⟨rfl⟩
  let _ : TopologicalSpace A := ⊥
  let _ : DiscreteTopology A := ⟨rfl⟩
  have hc : Continuous (fun y : Config d B => π ∘ y) :=
    continuous_pi fun i => (continuous_of_discreteTopology (f := π)).comp (continuous_apply i)
  have hs (t : Site d) : MapsTo (FullShift.shift (-t))
      ((fun y => π ∘ y) '' avoiding (↑F : Set (Pattern d B)))
      ((fun y => π ∘ y) '' avoiding (↑F : Set (Pattern d B))) := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨_, shift_avoid _ (-t) hy, rfl⟩
  rw [eq_avoiding_absent (((closed_avoid ↑F).isCompact.image hc).isClosed) hs]
  apply congrArg avoiding
  ext p
  constructor
  · intro hp
    refine ⟨p.entries, ?_, fun _ => Iff.rfl⟩
    intro y hy he
    apply hp _ ⟨y, hy, rfl⟩
    exact (entries_iff p (π ∘ y) 0).mp (fun z hz => by simpa using he z hz)
  · rintro ⟨w, hw, he⟩ _ ⟨y, hy, rfl⟩ hp
    exact hw y hy fun z hz => by
      simpa using (entries_iff p (π ∘ y) 0).mpr hp z ((he z).mp hz)

end SymbolicDynamics.Lattice
