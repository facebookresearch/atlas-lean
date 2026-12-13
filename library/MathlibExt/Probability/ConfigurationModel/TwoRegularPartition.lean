/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.ConfigurationPairing
public import MathlibExt.Probability.ChineseRestaurant
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cycle components of a uniform degree-two configuration

Give each labeled vertex two distinct stubs and draw a uniform perfect matching of all
stubs. We use the configuration-model `HalfEdge`, `Matching`, `mult` and `IsSimple` APIs.
The component partition of the resulting graph has the exact Chinese restaurant law
with parameter one half. This is an identity of laws on **labeled vertex partitions**,
not just an equality of block-size histograms or a moment comparison.

To add a vertex, either match its two stubs to each other, or open the matched pair at
an old stub and insert the new vertex between its endpoints. These $2n+1$ extensions
are bijective. A new singleton has one extension; an old component of size $s$ has
$2s$. Functions constant across every matched pair certify that subdividing the pair
preserves reachability among old labels. Hence the partition weights obey the same
seating recurrence as `ChineseRestaurant.crpProb` at parameter $1/2$.

Singleton blocks are loops and size-two blocks are double edges. Conditioning on
simplicity, when that event has positive probability, retains just partitions with no blocks
of either size and renormalizes. Without this conditioning, the connectivity probability is
$4^n/(2n\binom{2n}{n})$ for $n>0$, and the expected size of a named vertex's block is
$(2n+1)/3$. Picking the component of a named vertex is size-biased rather than uniform in general.

Source: A. Frieze and M. Karoński, *Introduction to Random Graphs*, §9.1,
pp. 183–185, for the labeled-pairing model only. The partition bridge, its exact
fibers and the consequences above are derived here. The law on stub pairings is
uniform; the induced matrix law need not be uniform.
-/

noncomputable section
open Finset Filter Topology SimpleGraph Equiv
open scoped ENNReal
open WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted (IsSimple)
open MathlibExt.GraphTheory.UndirectedConfigurationModelWanted
open MathlibExt.Biology.PopulationGenetics.ChineseRestaurant
namespace MathlibExt.Probability.ConfigurationModel.TwoRegularPartition

private abbrev H (n : ℕ) := HalfEdge (fun _ : Fin n ↦ 2)

private abbrev M (n : ℕ) := Matching (fun _ : Fin n ↦ 2)

private abbrev Part (n : ℕ) := Finpartition (univ : Finset (Fin n))

private abbrev Pairing (A : Type*) := {f : Equiv.Perm A // ∀ a, f a ≠ a ∧ f (f a) = a}

private def transPair {A B : Type*} (e : A ≃ B) : Pairing A ≃ Pairing B where
  toFun f := ⟨e.symm.trans (f.val.trans e), fun x ↦
    ⟨fun h ↦ (f.2 _).1 (by simpa using congrArg e.symm h), by simp [(f.2 _).2]⟩⟩
  invFun f := ⟨e.trans (f.val.trans e.symm), fun x ↦
    ⟨fun h ↦ (f.2 _).1 (by simpa using congrArg e h), by simp [(f.2 _).2]⟩⟩
  left_inv f := by
    apply Subtype.ext
    ext x
    simp
  right_inv f := by
    apply Subtype.ext
    ext x
    simp

private def split {n : ℕ} : H (n + 1) ≃ H n ⊕ Fin 2 where
  toFun h := Fin.lastCases (fun b : Fin 2 ↦ Sum.inr b) (fun i b ↦ Sum.inl ⟨i, b⟩) h.1 h.2
  invFun := Sum.elim (fun h ↦ ⟨h.1.castSucc, h.2⟩) (fun j ↦ ⟨Fin.last n, j⟩)
  left_inv := by
    rintro ⟨i, b⟩
    induction i using Fin.lastCases <;> simp
  right_inv := by
    rintro (⟨i, b⟩|b) <;> simp

private def flip2 := Equiv.swap (0 : Fin 2) 1

private def base {A : Type*} (f : Pairing A) : Pairing (A ⊕ Fin 2) :=
  ⟨Equiv.sumCongr f.val flip2, by
    rintro (a | b)
    · exact ⟨fun h ↦ (f.2 a).1 (Sum.inl.inj h), by simp [(f.2 _).2]⟩
    · fin_cases b <;> simp [flip2]⟩

private def S {A : Type*} [DecidableEq A] (c : Option A) : Equiv.Perm (A ⊕ Fin 2) :=
  match c with | none => Equiv.refl _ | some a => Equiv.swap (Sum.inl a) (Sum.inr 1)

private lemma S_inv {A : Type*} [DecidableEq A] (c : Option A) : (S c).symm = S c := by
  cases c <;> rfl

private def addPair {A : Type*} [DecidableEq A] (f : Pairing A) (c : Option A) :=
    transPair (S c) (base f)

private def tag {A : Type*} (f : Pairing (A ⊕ Fin 2)) : Option A := (f.val (.inr 0)).getLeft?

private lemma partner {A : Type*} (f : Pairing (A ⊕ Fin 2)) :
    f.val (.inr 0) = (tag f).elim (Sum.inr 1) Sum.inl := by
  have h := (f.2 (.inr 0)).1
  unfold tag
  cases e : f.val (.inr 0) with
  | inl a =>
    rfl
  | inr b =>
    fin_cases b <;> simp_all

private lemma add_at {A : Type*} [DecidableEq A] (f : Pairing A) (c : Option A) (z) :
    (addPair f c).val z = (S c) ((base f).val (S c z)) := by
      simp [addPair, transPair, S_inv]

private lemma tag_add {A : Type*} [DecidableEq A] (f : Pairing A) (c : Option A) :
    tag (addPair f c) = c := by
  unfold tag
  rw [add_at]
  cases c <;> simp [S, base, flip2, Equiv.swap_apply_def]

private lemma normalize {A : Type*} [DecidableEq A] (f : Pairing (A ⊕ Fin 2)) :
    (transPair (S (tag f)) f).val (.inr 0) = Sum.inr 1 := by
  have h := partner f
  change (S (tag f)) (f.val ((S (tag f)).symm (.inr 0))) = Sum.inr 1
  generalize ht : tag f = c at *
  cases c <;> simp_all [S, Equiv.swap_apply_def]

private lemma invert {A : Type*} [DecidableEq A] (c : Option A) (f : Pairing (A ⊕ Fin 2)) :
    transPair (S c) (transPair (S c) f) = f := by
  apply Subtype.ext
  ext z
  cases c <;> simp [transPair, S]

-- Normalizing the partner of the new first stub exposes a clean two-stub loop.
-- Both unused new stubs can then be removed without changing the old pairing.
private lemma old_exists {A : Type*} (f : Pairing (A ⊕ Fin 2)) (p : f.val (.inr 0) = .inr 1) : ∃ t :
    Pairing A, base t = f := by
  have p1 : f.val (.inr 1) = .inr 0 := by
    rw [← p, (f.2 _).2]
  have old (a : A) : ∃ b : A, f.val (.inl a) = .inl b := by
    cases e : f.val (.inl a) with
    | inl b =>
      exact ⟨_, rfl⟩
    | inr b =>
      fin_cases b
      · cases f.val.injective (e.trans p1.symm)
      · cases f.val.injective (e.trans p.symm)
  let g (a : A) := (old a).choose
  have eq (a : A) : f.val (.inl a) = .inl (g a) := (old a).choose_spec
  have inv : Function.Involutive g := by
    intro a
    apply Sum.inl.inj (β := Fin 2)
    rw [← eq, ← eq, (f.2 _).2]
  let t : Pairing A := ⟨inv.toPerm g, fun a ↦ ⟨fun h ↦
      (f.2 (.inl a)).1 ((eq a).trans (congrArg Sum.inl h)), inv a⟩⟩
  refine ⟨t, Subtype.ext (Equiv.ext (fun z ↦ ?_))⟩
  cases z with
  | inl a =>
    exact (eq a).symm
  | inr b =>
    fin_cases b
    · exact p.symm
    · exact p1.symm

private lemma base_inj {A : Type*} : Function.Injective (base (A := A)) := by
  intro f g e
  apply Subtype.ext
  ext x
  exact Sum.inl.inj (congrArg (fun t : Pairing (A ⊕ Fin 2) ↦ t.val (.inl x)) e)

private def grow (n : ℕ) : (M n × Option (H n)) ≃ M (n + 1) :=
  (Equiv.ofBijective (fun z : Pairing (H n) × Option (H n) ↦ addPair z.1 z.2) (by
    constructor
    · rintro ⟨f, c⟩ ⟨g, d⟩ h
      have eq := congrArg tag h
      change tag (addPair f c) = tag (addPair g d) at eq
      rw [tag_add, tag_add] at eq
      subst d
      suffices f = g by rw [this]
      apply base_inj
      apply (transPair (S c)).injective
      exact h
    · intro f
      obtain ⟨t, e⟩ := old_exists _ (normalize f)
      refine ⟨(t, tag f), ?_⟩
      change transPair (S (tag f)) (base t) = f
      rw [e, invert] )).trans (transPair split.symm)

private def safe {A V C : Type*} (f : Pairing A) (v : A → V) (color : V → C) :=
    ∀ a, color (v a) = color (v (f.val a))

-- Check subdivision against arbitrary colors constant on the ends of each pair.
private lemma after {A C : Type*} [DecidableEq A] (f : Pairing A) (ch : Option A) (old : A →
    C) (new : C) :
    (∀ z, Sum.elim old (fun _ : Fin 2 ↦ new) z = Sum.elim old (fun _ ↦
        new) ((addPair f ch).val z)) ↔
      (∀ a, old a = old (f.val a)) ∧ ∀ a ∈ ch, old a = new := by
  let col : A ⊕ Fin 2 → C := Sum.elim old (fun _ ↦ new)
  change (∀ z, col z = col ((addPair f ch).val z)) ↔ _
  have perm (P : A ⊕ Fin 2 → Prop) : (∀ z, P z) ↔ ∀ z, P ((S ch) z) := (S ch).surjective.forall
  have self (z) : S ch (S ch z) = z := by
    simpa only [S_inv] using (S ch).symm_apply_apply z
  rw [perm (fun z ↦ col z = col ((addPair f ch).val z))]
  simp_rw [add_at, self]
  cases ch with
  | none =>
    simp [S, base, col, Sum.forall]
  | some h =>
    have a (x : A) : col (S (some h) (.inl x)) = if x = h then new else old x := by
      by_cases e : x = h <;> simp [S, Equiv.swap_apply_def, col, e]
    have z : col (S (some h) (.inr 0)) = new := by
      simp [S, Equiv.swap_apply_def, col]
    have o : col (S (some h) (.inr 1)) = old h := by
      simp [S, col]
    change (∀ z, col (S (some h) z) = col (S (some h) ((base f).val z))) ↔ _
    constructor
    · intro H
      have eq := H (.inr 0)
      change _ = col (S (some h) (.inr 1)) at eq
      rw [z, o] at eq
      refine ⟨fun x ↦ ?_, by simpa using eq.symm⟩
      have b := H (.inl x)
      change col (S (some h) (.inl x)) = col (S (some h) (.inl (f.val x))) at b
      have idc (v : A) : col (S (some h) (.inl v)) = old v := by
        rw [a]
        split_ifs with e
        · exact e ▸ eq
        · rfl
      simpa only [idc] using b
    · rintro ⟨H, C⟩
      have eq : old h = new := C h rfl
      have no (z') : col (S (some h) z') = col z' := by
        cases z' with
        | inl x =>
          by_cases e : x = h <;> simp [e, col, eq, S, Equiv.swap_apply_def]
        | inr b =>
          fin_cases b
          · exact z
          · exact o.trans eq
      intro t
      rw [no, no]
      cases t with
      | inl x =>
        exact H x
      | inr b =>
        rfl

private lemma safe_grow {n} {C : Type*} (f : M n) (c : Option (H n)) (color : Fin (n + 1) → C) :
    safe (grow n (f, c)) Sigma.fst color ↔ safe f Sigma.fst (fun i ↦ color i.castSucc) ∧ ∀ a ∈ c,
        color a.1.castSucc = color (Fin.last n) := by
  unfold safe
  rw [(split.symm : H n⊕Fin 2 ≃ H (n + 1)).surjective.forall (p := fun a ↦ color a.1 =
    color ((grow n (f, c)).val a).1)]
  have eq (z : H n⊕Fin 2) : color (split.symm z).1 = Sum.elim (fun h : H n ↦
      color h.1.castSucc) (fun _ ↦ color (Fin.last n)) z := by
    cases z <;> rfl
  change (∀ z, color (split.symm z).1 =
      color ((transPair split.symm (addPair f c)).val (split.symm z)).1) ↔ _
  simp only [transPair, Equiv.coe_fn_mk, Equiv.trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
  simp_rw [eq]
  exact after ..

private lemma mult_pos {n} (f : M n) (i j : Fin n) : 0 < mult f i j ↔ ∃ a :
    H n, a.1 = i ∧ (f.val a).1 = j := by
  unfold mult WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted.mult
  simp [card_pos, Finset.Nonempty]

/-- **Vertex graph of the paired stubs.** Two distinct vertices are adjacent if at
least one actual matched pair joins them. Loops stay in the multiplicity matrix;
they do not affect vertex reachability.

Source: Frieze–Karoński, [§9.1, pp. 183–185](https://www.math.cmu.edu/~af1p/Book.pdf#page=193),
for the model. -/
@[expose] public def graph {n} (f : Matching (fun _ : Fin n ↦ 2)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun i j ↦ 0 < mult f i j)

/-- **Partition into actual connected components.** Take the reachability classes
of the graph of the matching, retaining isolated loop vertices as singleton blocks.

Source: partition bridge derived here for Frieze–Karoński's
[§9.1 model](https://www.math.cmu.edu/~af1p/Book.pdf#page=193). -/
public def partition {n} (f : Matching (fun _ : Fin n ↦ 2)) :
    Finpartition (univ : Finset (Fin n)) := by
  classical exact Finpartition.ofSetoid (graph f).reachableSetoid

private lemma memPart {n} (f : M n) (i j : Fin n) :
    j ∈ (partition f).part i ↔ (graph f).Reachable i j := by
  classical exact Finpartition.mem_part_ofSetoid_iff_rel

private lemma respect {n} {C : Type*} (f : M n) (p : Fin n → C) :
    safe f Sigma.fst p ↔ ∀ i j, (graph f).Reachable i j → p i = p j := by
  constructor
  · intro h i j ⟨w⟩
    induction w with
    | nil =>
      rfl
    | cons e w ih =>
      apply Eq.trans _ ih
      rcases e.2 with a | a <;> obtain ⟨x, xi, xj⟩ := (mult_pos f ..).mp a
      · simpa only [← xi, ← xj] using h x
      · simpa only [← xi, ← xj] using (h x).symm
  · intro h x
    by_cases eq : x.1 = (f.val x).1
    · exact congrArg p eq
    · exact h _ _ (show (graph f).Adj x.1 (f.val x).1 from ⟨eq, Or.inl ((mult_pos ..).mpr ⟨x, rfl,
          rfl⟩)⟩).reachable

private lemma reach_iff {n} (f : M n) (i j : Fin n) : (graph f).Reachable i j ↔ ∀ p :
    Fin n → Prop, safe f Sigma.fst p → (p i ↔ p j) := by
  constructor
  · intro h p s
    exact iff_of_eq ((respect ..).mp s i j h)
  · intro h
    let p (v : Fin n) := (graph f).Reachable i v
    have s := (respect f p).mpr (fun x y xy ↦ propext ⟨fun q ↦ q.trans xy, fun q ↦ q.trans xy.symm⟩)
    exact (h p s).mp (.refl _)

private lemma reduce_old {n} (f : M n) (c : Option (H n)) (i j : Fin n) :
    (graph (grow n (f, c))).Reachable i.castSucc j.castSucc ↔ (graph f).Reachable i j := by
  rw [reach_iff, reach_iff]
  constructor
  · intro h p safe
    let ext : Fin (n + 1) → Prop := Fin.lastCases (c.elim False (fun a ↦ p a.1)) p
    have x := h ext ((safe_grow ..).mpr (by simpa [ext] using And.intro safe (show ∀ a ∈ c, p a.1 =
        c.elim False (fun a ↦ p a.1) by cases c <;> simp)))
    simpa [ext] using x
  · intro h p s
    exact h (fun i ↦ p i.castSucc) ((safe_grow ..).mp s).1

private lemma reduce_last {n} (f : M n) (c : Option (H n)) (i : Fin n) :
    (graph (grow n (f, c))).Reachable (Fin.last n) i.castSucc ↔ ∃ a ∈ c,
    (graph f).Reachable a.1 i := by
  cases c with
  | none =>
    simp only [Option.not_mem_none, false_and, exists_false, iff_false]
    rw [reach_iff]
    intro h
    let p : Fin (n + 1) → Prop := Fin.lastCases True (fun _ : Fin n ↦ False)
    have z := h p ((safe_grow ..).mpr (by simp [p, safe]))
    simp [p] at z
  | some a =>
    simp only [Option.mem_some_iff, exists_eq_left']
    rw [reach_iff, reach_iff]
    constructor
    · intro h p s
      let ext : Fin (n + 1) → Prop := Fin.lastCases (p a.1) p
      have z := h ext ((safe_grow ..).mpr (by simpa [ext] using s))
      simpa [ext] using z
    · intro h p s
      obtain ⟨t, l⟩ := (safe_grow ..).mp s
      rw [← l a rfl]
      exact h (fun i ↦ p i.castSucc) t

private def blockChoice {n} (π : Part n) (c : Option (H n)) : Option π.parts :=
    c.map (fun a ↦ ⟨π.part a.1, π.part_mem.mpr (mem_univ _)⟩)

private lemma pull_mem {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (π : Finpartition (univ : Finset β)) (f : α → β) (x y : α) :
    y ∈ (π.comap f).part x ↔ f y ∈ π.part (f x) := by
  rw [Finpartition.mem_part_iff_exists, Finpartition.mem_part_iff_exists]
  constructor
  · rintro ⟨B, hB, hy, hx⟩
    obtain ⟨_, C, hC, rfl⟩ := Finpartition.mem_comap_parts.mp hB
    exact ⟨C, hC, (mem_filter.mp hy).2, (mem_filter.mp hx).2⟩
  · rintro ⟨C, hC, hy, hx⟩
    let B := univ.filter (fun a ↦ f a ∈ C)
    have bx : x ∈ B := mem_filter.mpr ⟨mem_univ _, hx⟩
    exact ⟨B, Finpartition.mem_comap_parts.mpr ⟨⟨x, bx⟩, C, hC, rfl⟩, mem_filter.mpr ⟨mem_univ _,
        hy⟩, bx⟩

private lemma last_block {n} (π : Part n) (c : Option π.parts) : (seat π c).part (Fin.last n)=
    c.elim {Fin.last n} (fun B ↦ insert (Fin.last n) (B.val.map Fin.castSuccEmb)) := by
  cases c with
  | none =>
    apply Finpartition.part_eq_of_mem <;> simp [seat, parts_newTable]
  | some b =>
    apply Finpartition.part_eq_of_mem <;> simp [seat, parts_joinTable]

private lemma ext_part {n} {p q : Part n} (eq : ∀ i j, j ∈ p.part i ↔ j ∈ q.part i) : p = q := by
  have same (i) : p.part i = q.part i := Finset.ext (eq i)
  ext B
  constructor
  · intro hb
    obtain ⟨i, hi⟩ := p.nonempty_of_mem_parts hb
    rw [← p.part_eq_of_mem hb hi, same]
    exact q.part_mem.mpr (mem_univ _)
  · intro hb
    obtain ⟨i, hi⟩ := q.nonempty_of_mem_parts hb
    rw [← q.part_eq_of_mem hb hi, ← same]
    exact p.part_mem.mpr (mem_univ _)

-- Compare blocks on old labels by restriction, then identify the last label
-- using its real path to the vertex of the chosen old stub.
private lemma grow_part {n} (f : M n) (c : Option (H n)) :
    partition (grow n (f, c)) = seat (partition f) (blockChoice (partition f) c) := by
  let π := partition f
  let q := seat π (blockChoice π c)
  have old (i j : Fin n) : j.castSucc ∈ (partition (grow n (f, c))).part i.castSucc ↔
      j.castSucc ∈ q.part i.castSucc := by
    rw [memPart, reduce_old, ← pull_mem q Fin.castSucc i j, comap_castSucc_seat]
    exact (memPart ..).symm
  have last (i : Fin n) : i.castSucc ∈ (partition (grow n (f, c))).part (Fin.last n) ↔
      i.castSucc ∈ q.part (Fin.last n) := by
    rw [memPart, reduce_last]
    dsimp only [q]
    rw [last_block]
    cases c with
    | none =>
      simp [blockChoice]
    | some a =>
      simp [blockChoice, Finset.mem_map, π, memPart]
  apply ext_part
  intro i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last =>
      simp [Finpartition.mem_part_self]
    | cast j =>
      exact last j
  | cast i =>
    induction j using Fin.lastCases with
    | cast j =>
      exact old i j
    | last =>
      have sym {m} (P : Part m) (a b : Fin m) : b ∈ P.part a ↔ a ∈ P.part b := by
        simp only [Finpartition.mem_part_iff_part_eq_part _ (mem_univ _) (mem_univ _)]
        exact eq_comm
      exact (sym _ _ _).trans ((last i).trans (sym _ _ _))

private def D (n : ℕ) := ∏ j ∈ range n, (2 * j + 1)

private lemma Dstep (n) : D (n + 1) = D n * (2 * n + 1) := prod_range_succ ..

private lemma Dpos (n : ℕ) : 0 < D n := prod_pos (fun _ _ ↦ by omega)

private lemma cardH (n : ℕ) : Fintype.card (H n) = 2 * n := by
  change Fintype.card (Σ _ : Fin n, Fin 2) = _
  simp [Fintype.card_sigma, mul_comm]

private lemma total (n : ℕ) : Fintype.card (M n) = D n := by
  induction n with
  | zero =>
    have : IsEmpty (H 0) := ⟨fun a ↦ Fin.elim0 a.1⟩
    let g : M 0 := ⟨Equiv.refl _, fun a ↦ isEmptyElim a⟩
    have : Unique (M 0) := ⟨⟨g⟩, fun x ↦ Subtype.ext (Equiv.ext (fun a ↦ isEmptyElim a))⟩
    simp [D]
  | succ n ih =>
    rw [← Fintype.card_congr (grow n), Fintype.card_prod, Fintype.card_option, cardH, ih, Dstep]

private def fiber {n} (π : Part n) := (univ.filter fun f : M n ↦ partition f = π).card

private def ways {n} {π : Part n} (c : Option π.parts) := c.elim 1 (fun B ↦ 2 * B.val.card)

private lemma choices {n} (π : Part n) (b : Option π.parts) :
    (∑ c : Option (H n), if blockChoice π c = b then 1 else 0) = ways b := by
  rw [Fintype.sum_option]
  cases b with
  | none =>
    simp [blockChoice, ways]
  | some B =>
    have eq (a : H n) : (blockChoice π (some a) = some B) ↔ a.1 ∈ B.val := by
      simp only [blockChoice, Option.map_some, Option.some.injEq, Subtype.ext_iff,
        π.part_eq_iff_mem B.property]
    simp only [blockChoice, Option.map_none, reduceCtorEq, ite_false, zero_add]
    change (∑ a : H n, if blockChoice π (some a) = some B then 1 else 0) = _
    simp_rw [eq]
    change (∑ a : (Σ _ : Fin n, Fin 2), if a.1 ∈ B.val then 1 else 0) = _
    rw [Fintype.sum_sigma]
    have row (i : Fin n) : (∑ _ : Fin 2, if i ∈ B.val then 1 else 0) = 2 *
        (if i ∈ B.val then 1 else 0) := by
      split_ifs <;> simp
    simp_rw [row]
    rw [← mul_sum, sum_boole, filter_mem_eq_inter, univ_inter]
    rfl

-- A given seating can originate only in the restriction of the resulting partition.
private lemma fiber_step {n} (π : Part n) (b : Option π.parts) :
    fiber (seat π b) = fiber π * ways b := by
  have row (f : M n) : (∑ c : Option (H n), if partition (grow n (f, c)) = seat π b then 1 else 0) =
      (if partition f = π then ways b else 0) := by
    by_cases e : partition f = π
    · subst π
      simp_rw [grow_part, (seat_injective _).eq_iff]
      simp only [ite_true]
      exact choices _ _
    · have no (c : Option (H n)) : partition (grow n (f, c)) ≠ seat π b := by
        rw [grow_part]
        intro eq
        have z := congrArg (Finpartition.comap Fin.castSucc) eq
        rw [comap_castSucc_seat, comap_castSucc_seat] at z
        exact e z
      simp [no, e]
  unfold fiber
  rw [card_filter, ← Equiv.sum_comp (grow n)]
  change (∑ x : M n × Option (H n), if partition (grow n x) = seat π b then 1 else 0) = _
  rw [Fintype.sum_prod_type]
  simp_rw [row]
  rw [card_filter, sum_mul]
  apply sum_congr rfl
  intro f _
  split_ifs <;> simp

private lemma step_half {n} (π : Part n) (b : Option π.parts) :
    seatWeight (1 / 2) π b = (ways b : ℝ) / (2 * n + 1) := by
  cases b <;> simp [seatWeight, ways] <;> field_simp

private lemma fiber_crp {n} (π : Part n) : (fiber π : ℝ) / (D n : ℝ) = crpProb (1 / 2) π := by
  induction n with
  | zero =>
    have e (P : Part 0) : P=⊥ := ext_part (fun i ↦ Fin.elim0 i)
    have count : fiber π = 1 := by
      unfold fiber
      simp [e, total, D]
    rw [count, e π]
    simp [D, crpProb, Finpartition.cardProd_bot]
  | succ n ih =>
    obtain ⟨c, e⟩ := exists_seat_eq π
    rw [← e, fiber_step, crpProb_seat (by norm_num : (0 : ℝ) < 1 / 2), step_half, ← ih]
    rw [Dstep]
    push_cast
    rw [div_mul_div_comm]

/-- **Uniform component-partition law.** The pushforward of the uniform law on
labeled pairings has the Chinese restaurant partition masses at parameter one half.
The statement counts pairings, not uniformly chosen multiplicity matrices.

Source: the partition bridge is derived here for Frieze–Karoński's
[§9.1 configuration model](https://www.math.cmu.edu/~af1p/Book.pdf#page=193). -/
public theorem partition_law {n} (π : Finpartition (univ : Finset (Fin n))) :
    ((univ.filter (fun f : Matching (fun _ : Fin n ↦ 2) ↦ partition f = π)).card : ℝ) /
      Fintype.card (Matching (fun _ : Fin n ↦ 2)) = crpProb (1 / 2) π := by
  rw [total]
  exact fiber_crp π

private lemma poch (n : ℕ) : (ascPochhammer ℝ n).eval (1 / 2) * (2 : ℝ) ^ n = (D n : ℝ) := by
  induction n with
  | zero =>
    simp [D]
  | succ n ih =>
    rw [ascPochhammer_succ_eval, pow_succ, Dstep, Nat.cast_mul, ← ih]
    push_cast
    ring

private def number {n} (π : Part n) := ∏ B ∈ π.parts, 2 ^ (B.card - 1) * (B.card - 1).factorial

private lemma block_powers {n} (π : Part n) :
    (∏ B ∈ π.parts, (2 : ℝ) ^ (B.card - 1)) * 2 ^ π.parts.card = 2 ^ n := by
  rw [← prod_const (s := π.parts) (b := (2 : ℝ)), ← prod_mul_distrib]
  have term (B : Finset (Fin n)) (h : B ∈ π.parts) : (2 : ℝ) ^ (B.card - 1) * 2 = 2 ^ B.card := by
    rw [← pow_succ, Nat.sub_add_cancel (card_pos.mpr (π.nonempty_of_mem_parts h))]
  rw [prod_congr rfl term, Finset.prod_pow_eq_pow_sum, π.sum_card_parts, card_univ,
    Fintype.card_fin]

/-- **Size of each labeled partition fiber.** A block of size $s$ supplies
$2^{s-1}(s-1)!$ connected stub pairings, also for $s=1$ and $s=2$.
The full sample space has $(2n-1)!!$ elements (empty product for $n=0$).

Source: derived here. Frieze–Karoński [§9.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=193)
supplies the configuration model only. -/
public theorem fiber_count {n} (π : Finpartition (univ : Finset (Fin n))) :
    (univ.filter (fun f : Matching (fun _ : Fin n ↦ 2) ↦ partition f = π)).card =
      ∏ B ∈ π.parts, 2 ^ (B.card - 1) * (B.card - 1).factorial := by
  change fiber π = number π
  apply Nat.cast_injective (R := ℝ)
  have h := fiber_crp π
  unfold crpProb Finpartition.cardProd at h
  rw [div_eq_div_iff (by exact_mod_cast (Dpos n).ne') (ascPochhammer_pos n _
    (by norm_num)).ne'] at h
  have a := poch n
  have b := block_powers π
  unfold number
  push_cast
  rw [prod_mul_distrib]
  rw [one_div, inv_pow] at h
  have pos := ascPochhammer_pos n (1 / 2 : ℝ) (by norm_num)
  have z := (eq_div_iff (by positivity : (2 : ℝ) ^ π.parts.card ≠ 0)).mpr b
  rw [z]
  rw [← a, ← one_div (2 : ℝ)] at h
  change (fiber π : ℝ) * (ascPochhammer ℝ n).eval (1 / 2) = _ at h
  apply (mul_left_inj' pos.ne').mp
  rw [h]
  ring

private def dest {n} (f : M n) (i : Fin n) (a : Fin 2) := (f.val ⟨i, a⟩).1

private lemma val_mult {n} (f : M n) (i j : Fin n) :
    mult f i j = (if dest f i 0 = j then 1 else 0) + (if dest f i 1 = j then 1 else 0) := by
  unfold mult WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted.mult
  rw [card_filter]
  change (∑ a : (Σ _ : Fin n, Fin 2), if a.1 = i ∧ (f.val a).1 = j then 1 else 0) = _
  rw [Fintype.sum_sigma]
  have row (k : Fin n) : (∑ b : Fin 2, if k = i ∧ dest f k b = j then 1 else 0) = if k =
      i then ((if dest f i 0 = j then 1 else 0) + (if dest f i 1 = j then 1 else 0)) else 0 := by
    rw [Fin.sum_univ_two]
    by_cases h : k = i <;> simp [h]
  change (∑ k, ∑ b : Fin 2, if k = i ∧ dest f k b = j then 1 else 0) = _
  rw [sum_congr rfl (fun k _ ↦ row k)]
  simp

private lemma near {n} (f : M n) (i : Fin n) (b : Fin 2) : dest f i b ∈ (partition f).part i := by
  rw [memPart]
  by_cases e : i = dest f i b
  · exact e ▸ .refl _
  · exact (show (graph f).Adj i (dest f i b) from ⟨e, Or.inl ((mult_pos ..).mpr ⟨⟨i, b⟩, rfl,
        rfl⟩)⟩).reachable

private lemma duplicate_part {n} (f : M n) (i : Fin n) (eq : dest f i 0 = dest f i 1) :
    (partition f).part i = {i, dest f i 0} := by
  let j := dest f i 0
  have dests (a : Fin 2) : (f.val ⟨i, a⟩).1 = j := by
    fin_cases a
    · rfl
    · exact eq.symm
  let v (a : Fin 2) : Fin 2 := (f.val ⟨i, a⟩).2
  have pv (a : Fin 2) : f.val ⟨i, a⟩ = ⟨j, v a⟩ := by
    exact Sigma.ext (dests a) (heq_of_eq rfl)
  have vi : Function.Injective v := by
    intro a b hv
    have z := f.val.injective ((pv a).trans ((congrArg (fun b : Fin 2 ↦ (⟨j,
        b⟩ : H n)) hv).trans (pv b).symm))
    simpa using z
  have sur := (Finite.injective_iff_surjective).mp vi
  have back (a : Fin 2) : (f.val ⟨j, a⟩).1 = i := by
    obtain ⟨b, rfl⟩ := sur a
    rw [← pv, (f.2 _).2]
  let P (k : Fin n) := k = i ∨ k = j
  have closed : safe f Sigma.fst P := by
    have imp (a : H n) : P a.1 → P (f.val a).1 := by
      obtain ⟨k, b⟩ := a
      rintro (rfl | rfl)
      · exact Or.inr (dests b)
      · exact Or.inl (back b)
    intro a
    apply propext
    exact ⟨imp a, fun h ↦ (f.2 a).2 ▸ imp (f.val a) h⟩
  have sub : (partition f).part i ⊆ {i, j} := by
    intro a ha
    have z := (reach_iff f i a).mp ((memPart ..).mp ha) P closed
    exact mem_insert.mpr (by simpa [P] using z.mp (Or.inl rfl))
  exact le_antisymm sub (by simp [insert_subset_iff, (partition f).mem_part_self, near])

private lemma duplicate {n} (f : M n) (i : Fin n) (eq : dest f i 0 = dest f i 1) :
    ((partition f).part i).card ≤ 2 := by
  rw [duplicate_part f i eq]
  exact (card_insert_le ..).trans (by simp)

private lemma loop_dup {n} (f : M n) (i : Fin n) (a : Fin 2) (loop : dest f i a = i) :
    dest f i 0 = dest f i 1 := by
  let b : Fin 2 := (f.val ⟨i, a⟩).2
  have eq : f.val ⟨i, a⟩ = ⟨i, b⟩ := Sigma.ext loop (heq_of_eq rfl)
  have ne : a ≠ b := by
    intro e
    exact (f.2 _).1 (eq.trans (congrArg (fun t : Fin 2 ↦ (⟨i, t⟩ : H n)) e.symm))
  have back : dest f i b = i := by
    unfold dest
    rw [← eq, (f.2 _).2]
  have cases (x : Fin 2) : x = 0 ∨ x = 1 := by
    omega
  rcases cases a with A | A <;> rcases cases b with B | B <;> grind

/-- **Simplicity excludes just the one- and two-vertex components.** A loop
uses both stubs at its vertex. A double edge uses both stubs at each endpoint.
Conversely a simple degree-two vertex has two distinct neighbors other than itself.

Source: derived here for Frieze–Karoński's
[§9.1 model](https://www.math.cmu.edu/~af1p/Book.pdf#page=193). -/
public theorem simple_iff {n} (f : Matching (fun _ : Fin n ↦ 2)) :
    IsSimple f ↔ ∀ B ∈ (partition f).parts, 3 ≤ B.card := by
  change ((∀ i, mult f i i = 0) ∧ ∀ i j, mult f i j ≤ 1) ↔ _
  constructor
  · rintro ⟨loops, doubles⟩ B hB
    obtain ⟨i, hi⟩ := (partition f).nonempty_of_mem_parts hB
    have pos (a : Fin 2) : 0 < mult f i (dest f i a) := (mult_pos ..).mpr ⟨⟨i, a⟩, rfl, rfl⟩
    have nei (a : Fin 2) : dest f i a ≠ i := fun e ↦ by
      have h := pos a
      rw [e, loops] at h
      omega
    have distinct : dest f i 0 ≠ dest f i 1 := by
      intro h
      have d := doubles i (dest f i 1)
      rw [val_mult] at d
      simp [h] at d
    have sub : {i, dest f i 0, dest f i 1} ⊆ B := by
      rw [←(partition f).part_eq_of_mem hB hi]
      simp [insert_subset_iff, near, (partition f).mem_part_self]
    have h := card_le_card sub
    simpa [card_insert_of_notMem, Ne.symm (nei 0), Ne.symm (nei 1), distinct] using h
  · intro h
    have nodup (i : Fin n) : dest f i 0 ≠ dest f i 1 := fun e ↦ by
      have b := duplicate f i e
      have a := h _ ((partition f).part_mem.mpr (mem_univ i))
      omega
    constructor
    · intro i
      have notloop (a : Fin 2) : dest f i a ≠ i := fun e ↦ nodup i (loop_dup f i a e)
      simp [val_mult, notloop]
    · intro i j
      rw [val_mult]
      by_cases a : dest f i 0 = j <;> by_cases b :
          dest f i 1 = j <;> simp only [a, b, ite_true, ite_false] <;>
          first | decide | exact (nodup i (a.trans b.symm)).elim

/-- **Singleton components are loops, and two-vertex components are double edges.**
Multiplicity two on the diagonal records the two ends of one loop. Off the diagonal
the two distinct edges exhaust both vertices' stubs.

Source: derived here for the degree-two model of Frieze–Karoński,
[§9.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=193). -/
public theorem small_components {n} (f : Matching (fun _ : Fin n ↦ 2)) (i : Fin n) :
    (((partition f).part i).card = 1 ↔ mult f i i = 2) ∧
      (((partition f).part i).card = 2 ↔ ∃ j, j ≠ i ∧ mult f i j = 2) := by
  let B := (partition f).part i
  have self : i ∈ B := (partition f).mem_part_self.mpr (mem_univ i)
  have inB (a : Fin 2) : dest f i a ∈ B := near f i a
  have twice (j : Fin n) : mult f i j = 2 ↔ dest f i 0 = j ∧ dest f i 1 = j := by
    rw [val_mult]
    split_ifs <;> simp_all
  have block {j} (a : mult f i j = 2) : B = {i, j} := by
    obtain ⟨l, r⟩ := (twice j).mp a
    exact (duplicate_part f i (l.trans r.symm)).trans (by rw [l])
  change (B.card = 1 ↔ _) ∧ (B.card = 2 ↔ _)
  constructor
  · constructor
    · intro h
      obtain ⟨v, hv⟩ := card_eq_one.mp h
      have z : i = v := mem_singleton.mp (hv ▸ self)
      exact (twice i).mpr ⟨(mem_singleton.mp (hv ▸ inB 0)).trans z.symm,
        (mem_singleton.mp (hv ▸ inB 1)).trans z.symm⟩
    · intro h
      simp [block h]
  · constructor
    · intro h
      have nonloop (a : Fin 2) : dest f i a ≠ i := by
        intro eq
        have dup := loop_dup f i a eq
        have v := duplicate_part f i dup
        have di : dest f i 0 = i := by
          fin_cases a
          · exact eq
          · exact dup.trans eq
        change B = _ at v
        rw [di] at v
        simp [v] at h
      have b : insert i ({dest f i 0, dest f i 1} : Finset _) ⊆ B := by
        simp [insert_subset_iff, self, inB]
      have eq : dest f i 0 = dest f i 1 := by
        by_contra ne
        have u := card_le_card b
        rw [h, card_insert_of_notMem (by simp [Ne.symm (nonloop 0), Ne.symm (nonloop 1)]),
          card_pair ne] at u
        omega
      exact ⟨_, nonloop 0, (twice _).mpr ⟨rfl, eq.symm⟩⟩
    · rintro ⟨j, ne, h⟩
      rw [block h, card_pair (Ne.symm ne)]

/-- **Size of the labeled pairing space.** There are $(2n-1)!!$ pairings, with
the empty product equal to one. Each additional vertex multiplies the count by $2n+1$.

Source: Frieze–Karoński [§9.1, (9.1)](https://www.math.cmu.edu/~af1p/Book.pdf#page=194)
for the pairing model; here the count also follows from vertex insertion. -/
public theorem pairing_count (n : ℕ) : Fintype.card (Matching (fun _ : Fin n ↦ 2)) =
    ∏ j ∈ range n, (2 * j + 1) := total n

private def avg {n} (F : M n → ℝ) := (∑ f, F f) / (D n : ℝ)

private lemma avg_const (n) (v : ℝ) : avg (fun _ : M n ↦ v) = v := by
  simp [avg, total]
  field_simp [(show (D n : ℝ) ≠ 0 by exact_mod_cast (Dpos n).ne')]

private lemma avg_sum {n} {α : Type*} [Fintype α] (F : α → M n → ℝ) :
    avg (fun f ↦ ∑ i, F i f) = ∑ i, avg (F i) := by
  unfold avg
  rw [sum_comm, sum_div]

private lemma avg_grow {n} (F : M (n + 1) → ℝ) :
    avg F = avg (fun f : M n ↦ ∑ c : Option (H n), F (grow n (f, c))) / (2 * n + 1) := by
  unfold avg
  rw [← Equiv.sum_comp (grow n), Fintype.sum_prod_type, Dstep, Nat.cast_mul, div_div]
  push_cast
  rfl

private lemma mean_from_pairs {n} (i : Fin n) (p : ℝ) (h : ∀ j, j ≠ i → avg (fun f : M n ↦
    if j ∈ (partition f).part i then (1 : ℝ) else 0) = p) : avg (fun f : M n ↦
    ((partition f).part i).card) = 1 + (n - 1 : ℝ) * p := by
  have eq (f : M n) : (((partition f).part i).card : ℝ) = ∑ j :
      Fin n, if j ∈ (partition f).part i then 1 else 0 := by
    simp
  simp_rw [eq]
  rw [avg_sum, ← sum_erase_add _ _ (mem_univ i), sum_congr rfl (g := fun _ ↦ p) (fun j hj ↦
    h j (mem_erase.mp hj).1)]
  simp [Finpartition.mem_part_self, avg_const, Nat.cast_sub (show 1 ≤ n by have := i.isLt; omega),
    add_comm]

private lemma memOld {n} (f : M n) (c : Option (H n)) (i j : Fin n) :
    j.castSucc ∈ (partition (grow n (f, c))).part i.castSucc ↔ j ∈ (partition f).part i := by
  rw [memPart, reduce_old, memPart]

private lemma memNew {n} (f : M n) (c : Option (H n)) (i : Fin n) :
    i.castSucc ∈ (partition (grow n (f, c))).part (Fin.last n) ↔ ∃ a ∈ c,
    a.1 ∈ (partition f).part i := by
  simp_rw [memPart, reduce_last]
  apply exists_congr
  intro a
  exact and_congr Iff.rfl ⟨SimpleGraph.Reachable.symm, SimpleGraph.Reachable.symm⟩

private lemma sym_mem {n} (p : Part n) (i j : Fin n) : i ∈ p.part j ↔ j ∈ p.part i := by
  simp only [Finpartition.mem_part_iff_part_eq_part _ (mem_univ _) (mem_univ _)]
  exact eq_comm

private lemma sum_stubs {n} (B : Finset (Fin n)) :
    (∑ a : H n, if a.1 ∈ B then (1 : ℝ) else 0) = 2 * B.card := by
  change (∑ a : (Σ _ : Fin n, Fin 2), if a.1 ∈ B then (1 : ℝ) else 0) = _
  rw [Fintype.sum_sigma]
  have row (i : Fin n) : (∑ _ : Fin 2, if i ∈ B then (1 : ℝ) else 0) = 2 *
      (if i ∈ B then 1 else 0) := by
    split_ifs <;> simp
  simp_rw [row]
  rw [← mul_sum, sum_boole, filter_mem_eq_inter, univ_inter]

-- Insertions preserve old pair connectivity. For a new and an old vertex, the
-- number of successful insertion choices is twice the old component size.
private lemma pair_mass (n : ℕ) (i j : Fin n) (ne : j ≠ i) :
    avg (fun f : M n ↦ if j ∈ (partition f).part i then (1 : ℝ) else 0) = 2 / 3 := by
  induction n with
  | zero =>
    exact Fin.elim0 i
  | succ n ih =>
    have next (i : Fin n) : avg (fun f : M (n + 1) ↦
        if i.castSucc ∈ (partition f).part (Fin.last n) then (1 : ℝ) else 0) = 2 / 3 := by
      rw [avg_grow]
      simp_rw [memNew, Fintype.sum_option]
      simp only [Option.not_mem_none, Option.mem_some_iff, exists_eq_left', false_and, exists_false,
        ite_false, zero_add, sum_stubs]
      have h := mean_from_pairs i (2 / 3) (fun j e ↦ ih i j e)
      change avg (fun f : M n ↦ 2 * ((partition f).part i).card) / (2 * n + 1 : ℝ) = _
      unfold avg
      rw [← mul_sum, mul_div_assoc]
      change 2 * avg (fun f : M n ↦ ((partition f).part i).card) / (2 * n + 1 : ℝ) = _
      rw [h]
      field_simp
      ring
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last =>
        exact (ne rfl).elim
      | cast j =>
        exact next j
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        simp_rw [sym_mem _ (Fin.last n) i.castSucc]
        exact next i
      | cast j =>
        rw [avg_grow]
        simp_rw [memOld, sum_const]
        simp only [card_univ, Fintype.card_option, cardH, nsmul_eq_mul, Nat.cast_add_one,
          Nat.cast_mul]
        norm_num only [Nat.cast_zero, zero_add, one_add_one_eq_two]
        unfold avg
        rw [← mul_sum, mul_div_assoc]
        change (2 * n + 1 : ℝ) * avg (fun f : M n ↦ if j ∈ (partition f).part i then 1 else 0) /
            (2 * n + 1) = _
        rw [ih i j (fun e ↦ ne (congrArg Fin.castSucc e))]
        field_simp

/-- **Two specified vertices are in the same component with probability two thirds.**
The labels must be different; the identity is exact before conditioning on simplicity.

Source: derived here by insertion for Frieze–Karoński's
[§9.1 model](https://www.math.cmu.edu/~af1p/Book.pdf#page=193). -/
public theorem pair_connection {n} (i j : Fin n) (ne : i ≠ j) :
    ((univ.filter fun f : Matching (fun _ : Fin n ↦ 2) ↦ j ∈ (partition f).part i).card : ℝ) /
      Fintype.card (Matching (fun _ : Fin n ↦ 2)) = 2 / 3 := by
  rw [total]
  have h := pair_mass n i j ne.symm
  unfold avg at h
  simpa using h

/-- **Mean size of a named vertex's component.** Every other vertex has probability
$2/3$ of sharing that component. This is a size-biased pick, in general not a uniform
pick among the components.

Source: derived here by insertion into the uniform pairings of Frieze–Karoński's
[§9.1 model](https://www.math.cmu.edu/~af1p/Book.pdf#page=193). -/
public theorem rooted_mean {n} (i : Fin n) :
    (∑ f : Matching (fun _ : Fin n ↦ 2), (((partition f).part i).card : ℝ)) /
      Fintype.card (Matching (fun _ : Fin n ↦ 2)) = (2 * n + 1 : ℝ) / 3 := by
  rw [total]
  have h := mean_from_pairs i (2 / 3) (fun j e ↦ pair_mass n i j e)
  change avg _ = _
  rw [h]
  ring

private lemma connected_top {n} (hn : 0 < n) (f : M n) : (graph f).Connected ↔ partition f = ⊤ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have b : univ ∈ (⊤ : Part n).parts := by
    change univ ∈ (if h : (univ : Finset (Fin n)) = ⊥ then _ else Finpartition.indiscrete h).parts
    rw [dite_eq_right (by simpa using (univ_nonempty (α := Fin n)).ne_empty)]
    simp [Finpartition.indiscrete]
  have all (i : Fin n) : (⊤ : Part n).part i = univ := Finpartition.part_eq_of_mem _ b (mem_univ _)
  constructor
  · intro h
    apply ext_part
    intro i j
    rw [memPart, all]
    exact iff_of_true (h i j) (mem_univ _)
  · intro h
    apply (graph f).connected_iff_exists_forall_reachable.mpr
    refine ⟨⟨0, hn⟩, ?_⟩
    intro j
    rw [← memPart, h, all]
    exact mem_univ _

private lemma top_count (n : ℕ) (hn : 0 < n) :
    fiber (n := n) ⊤=2 ^ (n - 1) * (n - 1).factorial := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have z := fiber_count (n := n) ⊤
  change fiber (n := n) ⊤=(⊤ : Part n).cardProd (fun s ↦ 2 ^ (s - 1) * (s - 1).factorial) at z
  simpa [Finpartition.cardProd_top univ_nonempty] using z

private lemma factorial_eq (n : ℕ) : D n * 2 ^ n * n.factorial = (2 * n).factorial := by
  induction n with
  | zero =>
    simp [D]
  | succ n ih =>
    rw [Dstep, pow_succ, Nat.factorial_succ, show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
      Nat.factorial_succ (2 * n + 1), Nat.factorial_succ (2 * n), ← ih]
    ring

private lemma central (n : ℕ) : n.centralBinom * n.factorial * n.factorial = (2 * n).factorial := by
  simpa [Nat.centralBinom, two_mul] using Nat.choose_mul_factorial_mul_factorial (n := n + n) (k :=
      n) (by omega)
open scoped Classical in
/-- **Connectivity probability of the pairing multigraph.** Before conditioning
on simplicity, count pairings whose vertex graph is connected. For a nonempty vertex set
this is the mass of the single-block partition. For zero vertices the unique pairing has the
empty partition and the graph is not connected, so the probability is zero. Loops and double
edges are allowed.

Source: derived here from the partition bridge for Frieze–Karoński's
[§9.1 model](https://www.math.cmu.edu/~af1p/Book.pdf#page=193). -/
@[expose] public def connectedProb (n : ℕ) :=
  ((univ.filter (fun f : Matching (fun _ : Fin n ↦ 2) ↦ (graph f).Connected)).card : ℝ) /
      Fintype.card (Matching (fun _ : Fin n ↦ 2))

/-- **Exact one-component law.** For $n>0$, the connectivity probability is
$2^{n-1}(n-1)!/(2n-1)!!=4^n/(2n{2n\choose n})$.

Source: derived here by counting the single-block fiber in the configuration
model of Frieze–Karoński, [§9.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=193). -/
public theorem connected_exact (n : ℕ) (hn : 0 < n) :
    connectedProb n = 2 ^ (n - 1) * ((n - 1).factorial : ℝ) / (∏ j ∈ range n, (2 * j + 1 : ℝ)) ∧
    connectedProb n = 4 ^ n / (2 * n * (n.centralBinom : ℝ)) := by
  classical
  have prob : connectedProb n = ((2 : ℝ) ^ (n - 1) * (n - 1).factorial) / (D n : ℝ) := by
    unfold connectedProb
    simp_rw [connected_top hn]
    change (fiber (n := n) ⊤:ℝ) / _ = _
    rw [top_count _ hn, total]
    push_cast
    rfl
  refine ⟨by simpa [D] using prob, ?_⟩
  have f : (D n : ℝ) * 2 ^ n * n.factorial = (n.centralBinom : ℝ) * n.factorial * n.factorial := by
    exact_mod_cast (factorial_eq n).trans (central n).symm
  have nz : (n.factorial : ℝ) ≠ 0 := by
    positivity
  have e := (mul_left_inj' nz).mp f
  have eq : (n : ℝ) * (n - 1).factorial = (n.factorial : ℝ) := by
    exact_mod_cast Nat.mul_factorial_pred hn.ne'
  have two : (2 : ℝ) ^ (n - 1) * 2 = 2 ^ n := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  have cn : (0 : ℝ) < n.centralBinom := by
    exact_mod_cast Nat.centralBinom_pos n
  rw [prob, show (4 : ℝ) ^ n = 2 ^ n * 2 ^ n by rw [← mul_pow]; norm_num]
  field_simp [(show (D n : ℝ) ≠ 0 by exact_mod_cast (Dpos n).ne'), cn.ne',
      Nat.cast_ne_zero.mpr hn.ne']
  linear_combination - ((2 : ℝ) ^ n) * e + (n.centralBinom : ℝ) * 2 ^ n * eq + n * n.centralBinom *
      (n - 1).factorial * two

/-- **Square-root scale of connectivity.** The probability decays as
$\sqrt{\pi}/(2\sqrt n)$. The normalization here is for uniform labeled
pairings, not for pairings conditioned on simplicity.

Source: derived here from the exact graph probability and Wallis' product. -/
public theorem connectivity_limit : Tendsto (fun n : ℕ ↦ Real.sqrt n * connectedProb n) atTop
    (𝓝 (Real.sqrt Real.pi / 2)) := by
  have w := Real.Wallis.tendsto_W_nhds_pi_div_two
  have small := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 4
  have z := w.mul ((tendsto_const_nhds (x := (1 / 2 : ℝ))).add small)
  norm_num at z
  have sq : Tendsto (fun n : ℕ ↦ (Real.sqrt n * connectedProb n) ^ 2) atTop (𝓝 (Real.pi / 4)) := by
    rw [show Real.pi / 4 = Real.pi / 2 * (1 / 2) by ring]
    apply z.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have cn : (0 : ℝ) < n.centralBinom := by
      exact_mod_cast Nat.centralBinom_pos n
    have fac : (n.centralBinom : ℝ) * n.factorial * n.factorial = ((2 * n).factorial : ℝ) := by
      exact_mod_cast central n
    change Real.Wallis.W n * (1 / 2 + (n : ℝ)⁻¹ / 4) = _
    rw [Real.Wallis.W_eq_factorial_ratio, (connected_exact n hn).2, ← fac,
      mul_pow (Real.sqrt (n : ℝ)) _ 2, Real.sq_sqrt (Nat.cast_nonneg _), show (2 : ℝ) ^ (4 * n) =
      (4 ^ n) ^ 2 by rw [← pow_mul, show 4 * n = 2 * (n * 2) by omega, pow_mul]; norm_num]
    field_simp [cn.ne', Nat.cast_ne_zero.mpr hn.ne']
    ring
  have s := (Real.continuous_sqrt.tendsto _).comp sq
  have four : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [Real.sqrt_div (by positivity), four] at s
  apply s.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  change Real.sqrt (_ ^ 2) = _
  rw [Real.sqrt_sq]
  rw [(connected_exact _ hn).2]
  positivity

private abbrev Simple {n} (f : M n) := IsSimple f

private def allowed {n} (π : Part n) := ∀ B ∈ π.parts, 3 ≤ B.card
open scoped Classical in
/-- **Partition law conditioned on simplicity.** Keep only partitions with no
one- or two-vertex blocks and normalize their half-parameter restaurant weights.
This is a conditional probability law only when some simple pairing exists. At one or two
vertices there is none: real division by zero returns zero for every partition, not a
probability distribution.

Source: derived here from the component partition of the model in
Frieze–Karoński, [§9.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=193). -/
public theorem simple_law {n} (π : Finpartition (univ : Finset (Fin n))) :
    ((univ.filter fun f : Matching (fun _ : Fin n ↦ 2) ↦ IsSimple f ∧ partition f = π).card : ℝ) /
        (univ.filter fun f : Matching (fun _ : Fin n ↦ 2) ↦ IsSimple f).card =
      (if ∀ B ∈ π.parts, 3 ≤ B.card then crpProb (1 / 2) π else 0) /
        ∑ q : Finpartition (univ : Finset (Fin n)),
          if ∀ B ∈ q.parts, 3 ≤ B.card then crpProb (1 / 2) q else 0 := by
  classical
  let F (q : Part n) := (univ.filter fun f : M n ↦ Simple f ∧ partition f = q).card
  have counts (q : Part n) : F q = (if allowed q then fiber q else 0) := by
    unfold F fiber
    by_cases h : allowed q
    · rw [ite_eq_left h]
      congr 1
      ext f
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · exact And.right
      · intro e
        exact ⟨(simple_iff f).mpr (e ▸ h), e⟩
    · rw [ite_eq_right h, card_eq_zero]
      apply eq_empty_iff_forall_notMem.mpr
      intro f hf
      obtain ⟨s, eq⟩ := (mem_filter.mp hf).2
      exact h (eq ▸ (simple_iff f).mp s)
  have mass (q : Part n) : (F q : ℝ) / (D n : ℝ) = (if allowed q then crpProb (1 /
      2) q else 0) := by
    rw [counts]
    by_cases h : allowed q <;> simp [h, fiber_crp]
  have tot : (∑ q, F q) = (univ.filter (Simple (n := n))).card := by
    have eq (q : Part n) : (univ.filter fun f : M n ↦ Simple f ∧ partition f = q) =
        (univ.filter Simple).filter (fun f ↦ partition f = q) := by
      ext
      simp
    simp only [F, eq]
    exact sum_card_fiberwise_eq_card_filter .. |>.trans (by simp)
  change (F π : ℝ) / ((univ.filter (Simple (n := n))).card : ℝ) = _
  have m (q : Part n) : (F q : ℝ) / (D n : ℝ) = (if ∀ B ∈ q.parts, 3 ≤ B.card then crpProb (1 /
      2) q else 0) := by
    by_cases a : allowed q <;> simpa [allowed, a] using mass q
  simp_rw [← m]
  rw [← sum_div, ← Nat.cast_sum, tot]
  exact (div_div_div_cancel_right₀ (show (D n : ℝ) ≠ 0 by exact_mod_cast (Dpos n).ne') _ _).symm

/-- **One-vertex insertion bijection on actual pairings.** `none` pairs the two
new stubs. Choosing an old stub breaks its pair and attaches the new vertex to
its two ends. The partner of the first new stub recovers the choice, so none
of the $2n+1$ possibilities over each old matching is identified with another.

Source: insertion and partition bridge derived here for Frieze–Karoński,
[§9.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=193). -/
public def insertEquiv (n : ℕ) :
    Matching (fun _ : Fin n ↦ 2) × Option (HalfEdge (fun _ : Fin n ↦ 2)) ≃
      Matching (fun _ : Fin (n + 1) ↦ 2) := grow n

/-- **The insertion rule on labeled blocks.** Pairing the two new stubs starts
a singleton table. Choosing an old stub seats the new vertex at the table
containing that stub's vertex, with two choices per old vertex there.

Source: partition transition derived here for Frieze–Karoński,
[§9.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=193). -/
public theorem insert_partition {n} (f : Matching (fun _ : Fin n ↦ 2))
    (c : Option (HalfEdge (fun _ : Fin n ↦ 2))) :
    partition (insertEquiv n (f, c)) = seat (partition f) (c.map fun a ↦
      ⟨(partition f).part a.1, (partition f).part_mem.mpr (mem_univ _)⟩) := grow_part f c

/-- **Components under insertion.** Old connectivity is unchanged. The new
vertex reaches an old label exactly if the chosen stub came from that label's
component. There is one choice for a new component and $2s$ for a block of size $s$.

Source: derived here for the
[§9.1 configuration model](https://www.math.cmu.edu/~af1p/Book.pdf#page=193)
of Frieze–Karoński. -/
public theorem insert_reachable {n} (f : Matching (fun _ : Fin n ↦ 2))
    (c : Option (HalfEdge (fun _ : Fin n ↦ 2))) :
    let G := graph (insertEquiv n (f, c))
    (∀ i j : Fin n, G.Reachable i.castSucc j.castSucc ↔ (graph f).Reachable i j) ∧
    (∀ i : Fin n, G.Reachable (Fin.last n) i.castSucc ↔ ∃ a ∈ c, (graph f).Reachable a.1 i) :=
  ⟨reduce_old f c, reduce_last f c⟩

/-- **Component membership is reachability.** The block of a label is taken in
the actual graph of the matching's multiplicity matrix.

Source: derived here for Frieze–Karoński,
[§9.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=193). -/
public theorem mem_component {n} (f : Matching (fun _ : Fin n ↦ 2)) (i j : Fin n) :
    j ∈ (partition f).part i ↔ (graph f).Reachable i j := memPart f i j

/-- **The same uniform pairing produces both probability laws for positive vertex count.**
The matrix pushforward is the existing undirected configuration model; the vertex-partition
pushforward is the existing half-parameter Chinese restaurant process. Uniformity is
imposed on the labelled stub pairing, not required of either pushforward.

Source: partition identification derived here from the model of Frieze–Karoński,
[§9.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=193). -/
public theorem joint_pushforward (n : ℕ) [NeZero n] :
    ∃ U : PMF (Matching (fun _ : Fin n ↦ 2)),
      (∀ f, U f = (Fintype.card (Matching (fun _ : Fin n ↦ 2)) : ℝ≥0∞)⁻¹) ∧
      U.map mult = (undirectedConfigurationModel (fun _ : Fin n ↦ 2) n (by simp [mul_comm])).val ∧
      U.map partition = crp (1 / 2) (by norm_num) n := by
  classical
  obtain ⟨U, h, e⟩ :=
    (undirectedConfigurationModel (fun _ : Fin n ↦ 2) n (by simp [mul_comm])).property
  refine ⟨U, h, e.symm, ?_⟩
  ext π
  rw [PMF.map_apply, tsum_fintype]
  simp_rw [h]
  rw [crp_apply, ← fiber_crp, ENNReal.ofReal_div_of_pos (by exact_mod_cast Dpos n)]
  simp [← Finset.sum_filter, eq_comm (a := π), fiber, total, nsmul_eq_mul, div_eq_mul_inv]

end MathlibExt.Probability.ConfigurationModel.TwoRegularPartition
