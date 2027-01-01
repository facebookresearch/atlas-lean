/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultipurposeFlowShopOutTreeLatenessDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# Membership in NP for the unit-time multipurpose flow shop with out-tree precedence and
maximum lateness

`multipurposeFlowShopOutTreeLateness_mem_NP` uses a table of start times and machines, one row
per job and one entry per stage. The verifier enumerates the jobs and stages from the lengths
of the due-date and machine-set lists. It checks `C_j - d_j ≤ K` using natural-number sums of
the positive and negative parts of the signed inputs. When a schedule meets this bound, each
start time for job `j` is below `d_j + K`. Thus a yes-instance has an accepted table whose
encoded length is at most cubic in the length of the canonical instance encoding.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopOutTreeLateness

open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed Prec PrecedenceWellFormed
  IsPrecedenceSchedule completionTime)

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop

section Helpers

private abbrev Input := MultipurposeFlowShopOutTreeLatenessInstance
private abbrev Table := List (List (ℕ × ℕ))

variable {A : Type}

private abbrev Loop (xs : List A) (p : ℕ → Prop) : Prop :=
  ∀ n ∈ List.range xs.length, p n

private theorem loop_iff {xs : List A} (p : ℕ → Prop) :
    Loop xs p ↔ ∀ i : Fin xs.length, p i.val := by
  simp only [Loop, List.mem_range, Nat.forall_lt_iff_fin]

private abbrev Different (l r : List ℕ) : Prop :=
  ¬ ((∀ n ∈ l, n ∈ r) ∧ ∀ n ∈ r, n ∈ l)

private abbrev Stages (m : ℕ) (xs : List (List ℕ)) : Prop :=
  0 < xs.length ∧ (∀ l ∈ xs, ∀ n ∈ l, n < m) ∧
    Loop xs fun i => Loop xs fun j => i ≠ j →
      Different (xs.getD i []) (xs.getD j [])

private abbrev OrderCheck (xs : List A) (es : List (ℕ × ℕ)) : Prop :=
  (∀ p ∈ es, p.1 < xs.length ∧ p.2 < xs.length) ∧
    (Loop xs fun i => (i, i) ∉ es) ∧
    Loop xs fun i => Loop xs fun j => Loop xs fun k =>
      (i, j) ∈ es → (j, k) ∈ es → (i, k) ∈ es

/-- Tests whether `es` lists `(a, k)` but no `c` below `xs.length` has both `(a, c)` and `(c, k)`
in `es`. -/
private def isImmediate (xs : List A) (es : List (ℕ × ℕ)) (a k : ℕ) : Bool :=
  decide ((a, k) ∈ es ∧ Loop xs fun c => ¬ ((a, c) ∈ es ∧ (c, k) ∈ es))

private abbrev TreeCheck (xs : List A) (es : List (ℕ × ℕ)) : Prop :=
  Loop xs fun k => Loop xs fun a => Loop xs fun b =>
    isImmediate xs es a k → isImmediate xs es b k → a = b

private def cell (z : Table) (i s : ℕ) : ℕ × ℕ :=
  (z.getD i []).getD s (0, 0)

/-- The lateness bound `C - d ≤ K` for an operation starting at `(cell z i s).1`, on the
positive and negative parts of `d` and `K`. -/
private abbrev Late (x : Input) (z : Table) (i s : ℕ) : Prop :=
  (cell z i s).1 + 1 + (x.2.2.1.getD i (0, 0)).2 + x.2.2.2.2.2 ≤
    (x.2.2.1.getD i (0, 0)).1 + x.2.2.2.2.1

private abbrev LocalCheck (x : Input) (z : Table) (i s : ℕ) : Prop :=
  (cell z i s).2 < x.1 ∧ (cell z i s).2 ∈ x.2.1.getD s [] ∧ Late x z i s

private abbrev PairCheck (x : Input) (z : Table) (i s j t : ℕ) : Prop :=
  (i = j → s + 1 = t → (cell z i s).1 < (cell z j t).1) ∧
    (¬ (i = j ∧ s = t) → (cell z i s).2 = (cell z j t).2 →
      (cell z i s).1 ≠ (cell z j t).1) ∧
    ((i, j) ∈ x.2.2.2.1 → (cell z i s).1 < (cell z j t).1)

private abbrev Schedule (x : Input) (z : Table) : Prop :=
  Loop x.2.2.1 fun i => Loop x.2.1 fun s =>
    LocalCheck x z i s ∧ Loop x.2.2.1 fun j => Loop x.2.1 fun t => PairCheck x z i s j t

private abbrev Valid (x : Input) : Prop :=
  Stages x.1 x.2.1 ∧ 0 < x.2.2.1.length ∧ OrderCheck x.2.2.1 x.2.2.2.1 ∧
    TreeCheck x.2.2.1 x.2.2.2.1

private def check (e : Input × Table) : Bool := decide (Valid e.1) && decide (Schedule e.1 e.2)

attribute [local fun_prop] PolyRaw.le

private theorem polyCheck : PolyRaw check := by
  unfold check Valid Stages OrderCheck TreeCheck Schedule isImmediate Loop Different LocalCheck
    PairCheck Late cell
  have impl (a b : Prop) [Decidable (a → b)] [Decidable a] [Decidable b] :
      decide (a → b) = (!decide a || decide b) := by simp [imp_iff_not_or]
  simp only [↓List.decide_forall_mem, ↓Bool.decide_and, ↓impl]
  fun_prop

private theorem stage_iff {xs : List (List ℕ)} (m : ℕ) :
    Stages m xs ↔ StagesWellFormed m xs := by
  have hd (l r : List ℕ) : Different l r ↔ l.toFinset ≠ r.toFinset := by
    simp only [Different, ne_eq, Finset.Subset.antisymm_iff, Finset.subset_iff,
      List.mem_toFinset]
  simp only [Stages, loop_iff, List.getD_eq_getElem _ _ (Fin.isLt _), hd,
    StagesWellFormed, List.length_pos_iff, List.nodup_iff_injective_get]
  constructor
  · rintro ⟨ha, hb, hc⟩
    refine ⟨ha, hb, ?_⟩
    intro i j he
    by_contra ne
    have hi : i.val < xs.length := by simpa using i.isLt
    have hj : j.val < xs.length := by simpa using j.isLt
    apply hc ⟨_, hi⟩ ⟨_, hj⟩ (fun e => ne (Fin.ext e))
    simpa [List.get_eq_getElem] using he
  · rintro ⟨ha, hb, hc⟩
    refine ⟨ha, hb, ?_⟩
    intro i j ne he
    have hi : i.val < (xs.map List.toFinset).length := by simp
    have hj : j.val < (xs.map List.toFinset).length := by simp
    have hij := hc (a₁ := ⟨_, hi⟩) (a₂ := ⟨_, hj⟩) (by simpa [List.get_eq_getElem] using he)
    exact ne (by simpa [Fin.ext_iff] using hij)

private theorem tree_iff (x : Input) :
    TreeCheck x.2.2.1 x.2.2.2.1 ↔
      ∀ k a b, ImmediatePredecessor x a k → ImmediatePredecessor x b k → a = b := by
  simp only [TreeCheck, isImmediate, decide_eq_true_eq, loop_iff, ImmediatePredecessor, Prec,
    Fin.val_inj]

private theorem wellFormed_iff (x : Input) : Valid x ↔ WellFormed x := by
  rw [Valid, stage_iff, tree_iff x]
  simp only [OrderCheck, loop_iff, WellFormed, PrecedenceWellFormed, List.length_pos_iff]
  constructor
  · rintro ⟨a, b, ⟨c, d, e⟩, f⟩
    exact ⟨a, b, ⟨c, { irrefl := d, trans := e }⟩, f⟩
  · rintro ⟨a, b, ⟨c, g⟩, f⟩
    exact ⟨a, b, ⟨c, g.irrefl, g.trans⟩, f⟩

private theorem unit_disjoint (a b : ℕ) :
    Disjoint (Finset.Ico a (a + 1)) (Finset.Ico b (b + 1)) ↔ a ≠ b := by
  simp only [Finset.disjoint_left, Finset.mem_Ico]
  constructor
  · intro h he
    exact h (a := a) ⟨le_rfl, by omega⟩ ⟨by omega, by omega⟩
  · rintro h n ⟨_, _⟩ ⟨_, _⟩
    omega

private theorem finish_iff {n r : ℕ} (σ : Fin n → Fin r → ℕ) (j : Fin n) (d : ℕ) :
    completionTime (fun _ _ => 1) σ j ≤ d ↔ ∀ s, σ j s < d := by
  simp [completionTime, Finset.sup_le_iff]

private theorem late_iff (x : Input) (z : Table) (i : Job x) (s : Stage x) :
    Late x z i s ↔ (((cell z i s).1 + 1 : ℕ) : ℤ) - dueDate x i ≤ bound x := by
  simp only [Late, dueDate, bound, List.getD_eq_getElem _ _ i.isLt, List.get_eq_getElem]
  omega

private theorem lateness_iff {x : Input} (hn : x.2.1 ≠ []) (σ : Job x → Stage x → ℕ)
    (j : Job x) :
    ((completionTime (fun _ _ => 1) σ j : ℕ) : ℤ) - dueDate x j ≤ bound x ↔
      ∀ s, ((σ j s + 1 : ℕ) : ℤ) - dueDate x j ≤ bound x := by
  constructor
  · intro h s
    have := (finish_iff σ j _).mp le_rfl s
    omega
  · intro h
    have h0 := h ⟨0, List.length_pos_iff.mpr hn⟩
    have hnat : completionTime (fun _ _ => 1) σ j ≤ (dueDate x j + bound x).toNat :=
      (finish_iff σ j _).mpr fun t => by
        have := h t
        omega
    omega

private theorem schedule_iff (x : Input) (z : Table) :
    Schedule x z ↔ ∀ i : Job x, ∀ s : Stage x,
      ((cell z i s).2 < x.1 ∧ (cell z i s).2 ∈ x.2.1.get s ∧ Late x z i s) ∧
      ∀ j : Job x, ∀ t : Stage x,
        (i = j → (s : ℕ) + 1 = t → (cell z i s).1 < (cell z j t).1) ∧
        ((i, s) ≠ (j, t) → (cell z i s).2 = (cell z j t).2 →
          (cell z i s).1 ≠ (cell z j t).1) ∧
        (Prec x.2.2.2.1 i j → (cell z i s).1 < (cell z j t).1) := by
  simp only [Schedule, loop_iff, LocalCheck, PairCheck, Prec,
    List.get_eq_getElem, List.getD_eq_getElem _ _ (Fin.isLt _),
    Fin.val_inj, ne_eq, Prod.mk.injEq]

private theorem check_iff (x : Input) (z : Table) :
    check (x, z) = true ↔ WellFormed x ∧ Schedule x z := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, wellFormed_iff]

private theorem sound (x : Input) (z : Table) (h : check (x, z) = true) :
    WellFormed x ∧ MultipurposeFlowShopOutTreeLatenessFeasible x := by
  obtain ⟨hw, hz⟩ := (check_iff x z).mp h
  have a := (schedule_iff x z).mp hz
  let σ := fun (i : Job x) (s : Stage x) => (cell z i s).1
  let m := fun (i : Job x) (s : Stage x) => (⟨(cell z i s).2, (a i s).1.1⟩ : Fin x.1)
  refine ⟨hw, σ, m, ⟨⟨fun i s => (a i s).1.2.1, ?_, ?_⟩, ?_⟩,
    fun i => (lateness_iff hw.1.1 σ i).mpr fun s => (late_iff x z i s).mp (a i s).1.2.2⟩
  · exact fun i s hs => ((a i s).2 i ⟨s.1 + 1, hs⟩).1 rfl rfl
  · exact fun i s j t ne he =>
      (unit_disjoint _ _).mpr (((a i s).2 j t).2.1 ne (congrArg Fin.val he))
  · exact fun i j hij t => (finish_iff σ i _).mpr fun s => ((a i s).2 j t).2.2 hij

private def tableOf (x : Input) (σ : Job x → Stage x → ℕ) (a : Job x → Stage x → Fin x.1) :
    Table :=
  List.ofFn fun i => List.ofFn fun s => (σ i s, (a i s : ℕ))

private theorem cell_tableOf (x : Input) (σ : Job x → Stage x → ℕ)
    (a : Job x → Stage x → Fin x.1) (i : Job x) (s : Stage x) :
    cell (tableOf x σ a) i s = (σ i s, (a i s : ℕ)) := by
  simp [cell, tableOf]

private theorem complete {x : Input} (hw : WellFormed x) {σ : Job x → Stage x → ℕ}
    {a : Job x → Stage x → Fin x.1}
    (hs : IsPrecedenceSchedule x.1 x.2.1 x.2.2.2.1 σ a)
    (hk : ∀ j, (completionTime (fun _ _ => 1) σ j : ℤ) - dueDate x j ≤ bound x) :
    check (x, tableOf x σ a) = true := by
  refine (check_iff x _).mpr ⟨hw, (schedule_iff x _).mpr fun i s => ?_⟩
  obtain ⟨⟨hμ, hflow, hmach⟩, hprec⟩ := hs
  have hl : Late x (tableOf x σ a) i s := by
    rw [late_iff, cell_tableOf]
    exact (lateness_iff hw.1.1 σ i).mp (hk i) s
  simp only [cell_tableOf]
  refine ⟨⟨(a i s).isLt, hμ i s, hl⟩, fun j t => ⟨?_, ?_, ?_⟩⟩
  · rintro rfl hst
    have ht : s.val + 1 < x.2.1.length := hst.symm ▸ t.isLt
    have he : (⟨s.val + 1, ht⟩ : Stage x) = t := Fin.ext hst
    simpa only [he, Nat.add_one_le_iff] using hflow i s ht
  · intro ne he
    exact (unit_disjoint _ _).mp (hmach i s j t ne (Fin.ext he))
  · intro hp
    exact (finish_iff σ i _).mp (hprec i j hp t) s

private theorem cert_length_le {i : Input} (σ : Job i → Stage i → ℕ)
    (a : Job i → Stage i → Fin i.1)
    (hk : ∀ j, (completionTime (fun _ _ => 1) σ j : ℤ) - dueDate i j ≤ bound i) :
    (bitEncode (tableOf i σ a)).length ≤ 15 * ((bitEncode i).length + 1) ^ 3 := by
  let N := (bitEncode i).length
  have ⟨hr, hn⟩ : i.2.1.length ≤ N ∧ i.2.2.1.length ≤ N := by
    have := PolyRaw.length_le_encode_list i.2.1
    have := PolyRaw.length_le_encode_list i.2.2.1
    simp only [N, PolyRaw.length_encode_prod]
    omega
  have hpair (j : Job i) (s : Stage i) :
      (bitEncode (σ j s, (a j s : ℕ))).length ≤ 3 * (N + 1) := by
    have hstart : σ j s ≤ (i.2.2.1.get j).1 + i.2.2.2.2.1 := by
      have := (finish_iff σ j _).mp le_rfl s
      have hj := hk j
      unfold dueDate bound at hj
      omega
    have ht := (PolyRaw.length_encode_nat_mono hstart).trans (PolyRaw.length_encode_add_le _ _)
    have hm := PolyRaw.length_encode_nat_mono (a j s).isLt.le
    have hd := PolyRaw.length_encode_mem_le (i.2.2.1.get_mem j)
    simp only [N, PolyRaw.length_encode_prod] at hd ⊢
    omega
  have hrow : ∀ row ∈ tableOf i σ a, (bitEncode row).length ≤ (N + 1) * (7 * (N + 1)) := by
    intro row hrow
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hrow
    refine (PolyRaw.length_encode_list_le _ (3 * (N + 1)) fun p hp => ?_).trans ?_
    · obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hp
      exact hpair j s
    · rw [List.length_ofFn]
      exact Nat.mul_le_mul (by omega) (by omega)
  refine (PolyRaw.length_encode_list_le _ _ hrow).trans ?_
  rw [tableOf, List.length_ofFn]
  calc
    _ ≤ (N + 1) * (15 * (N + 1) ^ 2) := Nat.mul_le_mul (by omega) (by nlinarith)
    _ = 15 * (N + 1) ^ 3 := by ring

end Helpers

/-- **`FMPM|outtree; p_ij = 1|L_max` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem multipurposeFlowShopOutTreeLateness_mem_NP :
    multipurposeFlowShopOutTreeLatenessDec ∈ Cslib.Complexity.NP
    := by
  have cp := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have dp := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ MultipurposeFlowShopOutTreeLatenessFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod
      (polyCanonical_list (polyCanonical_list polyCanonical_nat)) (polyCanonical_prod
        (polyCanonical_list cp) (polyCanonical_prod (polyCanonical_list cp) cp))))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list polyDecodable_nat)) (polyDecodable_prod
        (polyDecodable_list dp) (polyDecodable_prod (polyDecodable_list dp) dp))))
    (polyCanonical_list (polyCanonical_list cp)) (polyDecodable_list (polyDecodable_list dp))
    ?_ polyCheck sound (Polynomial.C 15 * (Polynomial.X + 1) ^ 3) ?_
  · intro x
    cases hx : bitDecode (α := Input) x <;> simp [multipurposeFlowShopOutTreeLatenessDec, hx]
  · rintro i ⟨hw, σ, a, hs, hk⟩
    refine ⟨tableOf i σ a, complete hw hs hk, ?_⟩
    simpa using cert_length_le σ a hk

end MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopOutTreeLateness
