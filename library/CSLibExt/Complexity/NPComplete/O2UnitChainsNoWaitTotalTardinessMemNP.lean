/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.O2UnitChainsNoWaitTotalTardinessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# NP membership for the two-machine no-wait open shop with chains and total tardiness

The certificate lists both start-time columns and an allowance for each job's tardiness.
A fourth list supplies job indices. It must contain zero and the successor of each index
below the job count, so the verifier checks every job even if the list is unordered or has
repeats. The two endpoint lists must each be duplicate-free. Strict precedence on the first
machine rules out directed cycles.
-/

namespace MetaMathlibExt.Complexity.NPComplete.O2UnitChainsNoWaitTotalTardiness

open F3UnitChainsLateJobs (F3UnitChainsLateJobsInstance WellFormed ChainsWellFormed)
open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Certificate := List ℕ × List ℕ × List ℕ × List ℕ

private def covers (r : List ℕ) (n : ℕ) : Bool :=
  decide (0 ∈ r) && r.all fun i => !decide (i < n) || decide (i + 1 ∈ r)

private def arc (n : ℕ) (a b : List ℕ) (e : ℕ × ℕ) : Bool :=
  decide (e.1 < n ∧ e.2 < n ∧
    a.getD e.1 0 < a.getD e.2 0 ∧ a.getD e.1 0 < b.getD e.2 0 ∧
    b.getD e.1 0 < a.getD e.2 0 ∧ b.getD e.1 0 < b.getD e.2 0)

private def job (ds a b t : List ℕ) (i : ℕ) : Bool :=
  let u := a.getD i 0
  let v := b.getD i 0
  decide ((u + 1 = v ∨ v + 1 = u) ∧ max u v + 1 - ds.getD i 0 ≤ t.getD i 0)

private def check (ds : List ℕ) (edges : List (ℕ × ℕ)) (k : ℕ) (r a b t : List ℕ) : Bool :=
  decide ((edges.map Prod.fst).Nodup ∧ (edges.map Prod.snd).Nodup ∧ a.Nodup ∧ b.Nodup) &&
    edges.all (fun e => arc ds.length a b e) &&
    r.all (fun i => !decide (i < ds.length) || job ds a b t i) && decide (t.sum ≤ k)

private def verify (x : F3UnitChainsLateJobsInstance) (y : Certificate) : Bool :=
  let ds := x.1
  let a := y.2.1
  let b := y.2.2.1
  let t := y.2.2.2
  decide (ds.length = a.length ∧ ds.length = b.length ∧ ds.length = t.length) &&
    covers y.1 ds.length && check ds x.2.1 x.2.2 y.1 a b t

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

private theorem polyVerify :
    PolyRaw (fun p : F3UnitChainsLateJobsInstance × Certificate => verify p.1 p.2) := by
  simp only [verify, covers, check, arc, job, ← List.dedup_eq_self, max_def, Bool.decide_and,
    Bool.decide_or]
  fun_prop

/-! ### Interpreting a certificate -/

private def Ordered {n : ℕ} (a b : Fin n → ℕ) (e : ℕ × ℕ) : Prop :=
  ∃ (hi : e.1 < n) (hj : e.2 < n),
    let i : Fin n := ⟨_, hi⟩
    let j : Fin n := ⟨_, hj⟩
    a i < a j ∧ a i < b j ∧ b i < a j ∧ b i < b j

private def Pass (ds : List ℕ) (edges : List (ℕ × ℕ)) (k : ℕ)
    (a b t : Fin ds.length → ℕ) : Prop :=
  (edges.map Prod.fst).Nodup ∧ (edges.map Prod.snd).Nodup ∧
  Function.Injective a ∧ Function.Injective b ∧
  (∀ e ∈ edges, Ordered a b e) ∧
  (∀ j, (a j + 1 = b j ∨ b j + 1 = a j) ∧ max (a j) (b j) + 1 - ds.get j ≤ t j) ∧
  ∑ j, t j ≤ k

private theorem check_spec {ds r : List ℕ} {edges : List (ℕ × ℕ)} {k : ℕ}
    {a b t : Fin ds.length → ℕ} (hr : covers r ds.length) :
    check ds edges k r (List.ofFn a) (List.ofFn b) (List.ofFn t) ↔ Pass ds edges k a b t := by
  have read (f : Fin ds.length → ℕ) {i : ℕ} (hi : i < ds.length) :
      (List.ofFn f).getD i 0 = f ⟨i, hi⟩ := by
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_ofFn]
  have ha (e : ℕ × ℕ) : arc ds.length (List.ofFn a) (List.ofFn b) e ↔ Ordered a b e := by
    simp only [arc, decide_eq_true_eq, Ordered]
    constructor <;> rintro ⟨hi, hj, h⟩ <;>
      exact ⟨hi, hj, by simpa only [read a hi, read a hj, read b hi, read b hj] using h⟩
  have hj (j : Fin ds.length) : job ds (List.ofFn a) (List.ofFn b) (List.ofFn t) j ↔
      (a j + 1 = b j ∨ b j + 1 = a j) ∧ max (a j) (b j) + 1 - ds.get j ≤ t j := by
    simp only [job, decide_eq_true_eq, read a j.isLt, read b j.isLt, read t j.isLt,
      List.getD_eq_get ds 0 j, Fin.eta]
  have allJobs (p : ℕ → Bool) : (r.all fun i => !decide (i < ds.length) || p i) ↔
      ∀ j : Fin ds.length, p j := by
    simp only [covers, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, or_iff_not_imp_left, not_not] at hr ⊢
    have mem (i : ℕ) (hi : i < ds.length) : i ∈ r := by
      induction i with
      | zero => exact hr.1
      | succ i ih => exact hr.2 i (ih (by omega)) (by omega)
    exact ⟨fun h j => h j (mem j j.isLt) j.isLt, fun h i _ hi => h ⟨i, hi⟩⟩
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.nodup_ofFn, allJobs, hj,
    List.all_eq_true, ha, Fin.sum_ofFn, Pass, and_assoc]

/-! ### From the checks to a schedule -/

private theorem pass_sound {ds : List ℕ} {edges : List (ℕ × ℕ)} {K : ℕ}
    {a b t : Fin ds.length → ℕ} (h : Pass ds edges K a b t) :
    WellFormed (ds, edges, K) ∧ O2UnitChainsNoWaitTotalTardinessFeasible (ds, edges, K) := by
  obtain ⟨hf, hs, ha, hb, ho, hj, ht⟩ := h
  constructor
  · refine ⟨hf.of_map Prod.fst, ?_, List.inj_on_of_nodup_map hf, List.inj_on_of_nodup_map hs, ?_⟩
    · intro e he
      obtain ⟨hi, hj, _⟩ := ho e he
      exact ⟨hi, hj⟩
    · let stamp (i : ℕ) := if h : i < ds.length then a ⟨i, h⟩ else 0
      have inc {i j : ℕ} (path : Relation.TransGen (fun u v => (u, v) ∈ edges) i j) :
          stamp i < stamp j := by
        induction path using Relation.TransGen.trans_induction_on with
        | single he =>
          obtain ⟨hi, hj, hlt, _⟩ := ho _ he
          simpa only [stamp, dite_eq_left hi, dite_eq_left hj] using hlt
        | trans _ _ h₁ h₂ => exact lt_trans h₁ h₂
      exact fun i path => (lt_irrefl (stamp i)) (inc path)
  · let σ (k : Fin 2) := if k = 0 then a else b
    refine ⟨σ, ⟨?_, ?_, ?_⟩, fun j => (hj j).1, ?_⟩
    · intro k
      exact if h : k = 0 then by simpa [σ, h] using ha else by simpa [σ, h] using hb
    · intro j k l e
      have h := (hj j).1
      change (if k = 0 then a else b) j = (if l = 0 then a else b) j at e
      split at e <;> split at e <;> omega
    · intro i j he k l
      obtain ⟨_, _, h₁, h₂, h₃, h₄⟩ := ho (i.val, j.val) he
      change (if k = 0 then a else b) i + 1 ≤ (if l = 0 then a else b) j
      split <;> split
      · exact h₁
      · exact h₂
      · exact h₃
      · exact h₄
    · exact (Finset.sum_le_sum (fun j _ => (hj j).2)).trans ht

private theorem as_column {n : ℕ} {l : List ℕ} (h : n = l.length) :
    ∃ a : Fin n → ℕ, l = List.ofFn a := by
  subst n
  exact ⟨l.get, (List.ofFn_get l).symm⟩

private theorem verify_sound (x : F3UnitChainsLateJobsInstance) (y : Certificate)
    (h : verify x y) : WellFormed x ∧ O2UnitChainsNoWaitTotalTardinessFeasible x := by
  obtain ⟨ds, edges, k⟩ := x
  obtain ⟨r, as, bs, ts⟩ := y
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨la, lb, lt⟩, hr⟩, hc⟩ := h
  obtain ⟨a, rfl⟩ := as_column la
  obtain ⟨b, rfl⟩ := as_column lb
  obtain ⟨t, rfl⟩ := as_column lt
  exact pass_sound ((check_spec hr).mp hc)

/-! ### Constructing a certificate -/

private def certificate {n : ℕ} (a b t : Fin n → ℕ) : Certificate :=
  (List.range (n + 1), List.ofFn a, List.ofFn b, List.ofFn t)

private theorem verify_complete {ds : List ℕ} {edges : List (ℕ × ℕ)} {k : ℕ}
    {a b t : Fin ds.length → ℕ} (h : Pass ds edges k a b t) :
    verify (ds, edges, k) (certificate a b t) := by
  have hr : covers (List.range (ds.length + 1)) ds.length := by
    simp only [covers, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, List.mem_range]
    exact ⟨by omega, fun _ _ => by omega⟩
  simp only [verify, certificate, Bool.and_eq_true, decide_eq_true_eq, List.length_ofFn,
    true_and, check_spec hr]
  exact ⟨hr, h⟩

-- Removing idle slots preserves order and, crucially, consecutive occupied times.
private theorem compact {ds : List ℕ} {edges : List (ℕ × ℕ)} {K : ℕ}
    (hw : WellFormed (ds, edges, K))
    (hf : O2UnitChainsNoWaitTotalTardinessFeasible (ds, edges, K)) :
    ∃ a b t, Pass ds edges K a b t ∧ ∀ j,
      a j ≤ 2 * ds.length ∧ b j ≤ 2 * ds.length ∧ t j ≤ 2 * ds.length + 1 := by
  change ChainsWellFormed ds.length edges at hw
  obtain ⟨hn, he, hu, hv, _⟩ := hw
  obtain ⟨σ, ⟨hinj, _, hp⟩, hnow, hsum⟩ := hf
  let S := Finset.univ.image (σ 0) ∪ Finset.univ.image (σ 1)
  have hm₀ (j) : σ 0 j ∈ S :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have hm₁ (j) : σ 1 j ∈ S :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  let rank (u : ℕ) := (S.filter (· < u)).card
  have small (u) : rank u ≤ 2 * ds.length := by
    refine (Finset.card_filter_le _ _).trans ((Finset.card_union_le _ _).trans ?_)
    rw [two_mul]
    exact Nat.add_le_add (Finset.card_image_le.trans (by simp))
      (Finset.card_image_le.trans (by simp))
  have early (u) : rank u ≤ u := by
    exact (Finset.card_le_card (t := Finset.range u)
      (fun _ h => Finset.mem_range.mpr (Finset.mem_filter.mp h).2)).trans_eq (Finset.card_range u)
  have strict {u v} (hu : u ∈ S) (h : u < v) : rank u < rank v := by
    apply Finset.card_lt_card
    refine ⟨Finset.monotone_filter_right S (fun _ _ e => lt_trans e h), ?_⟩
    intro sub
    exact (lt_irrefl u) (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr ⟨hu, h⟩))).2
  have step {u v} (hu : u ∈ S) (h : u + 1 = v) : rank u + 1 = rank v := by
    subst v
    refine Nat.le_antisymm (strict hu (Nat.lt_succ_self u))
      ((Finset.card_le_card ?_).trans (Finset.card_insert_le u (S.filter (· < u))))
    intro x hx
    obtain ⟨hm, hl⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_insert.mpr (or_iff_not_imp_left.mpr fun hne =>
      Finset.mem_filter.mpr ⟨hm, by omega⟩)
  have inj (k : Fin 2) (hm : ∀ j, σ k j ∈ S) : Function.Injective (fun j => rank (σ k j)) := by
    intro i j eq
    apply hinj k
    exact le_antisymm (le_of_not_gt (fun h => (strict (hm j) h).ne eq.symm))
      (le_of_not_gt (fun h => (strict (hm i) h).ne eq))
  let a := fun j => rank (σ 0 j)
  let b := fun j => rank (σ 1 j)
  let t := fun j => max (a j) (b j) + 1 - ds.get j
  refine ⟨a, b, t, ⟨?_, ?_, inj 0 hm₀, inj 1 hm₁, ?_, ?_, ?_⟩, ?_⟩
  · exact hn.map_on hu
  · exact hn.map_on hv
  · rintro ⟨u, v⟩ h
    obtain ⟨hi, hj⟩ := he _ h
    have e := hp ⟨u, hi⟩ ⟨v, hj⟩ h
    exact ⟨hi, hj, strict (hm₀ _) (e 0 0), strict (hm₀ _) (e 0 1),
      strict (hm₁ _) (e 1 0), strict (hm₁ _) (e 1 1)⟩
  · exact fun j => ⟨(hnow j).imp (step (hm₀ j)) (step (hm₁ j)), le_rfl⟩
  · refine le_trans (Finset.sum_le_sum ?_) hsum
    exact fun j _ => Nat.sub_le_sub_right (Nat.succ_le_succ (max_le_max (early _) (early _))) _
  · intro j
    exact ⟨small _, small _, (Nat.sub_le _ _).trans (Nat.succ_le_succ (max_le (small _) (small _)))⟩

private theorem short {n m : ℕ} (hn : n ≤ m) {a b t : Fin n → ℕ}
    (h : ∀ j, a j ≤ 2 * n ∧ b j ≤ 2 * n ∧ t j ≤ 2 * n + 1) :
    (bitEncode (certificate a b t)).length ≤ 100 * (m + 1) ^ 2 := by
  let L := 2 * m + 2
  have col (f : Fin n → ℕ) (hf : ∀ i, f i ≤ 2 * n + 1) :
      (bitEncode (List.ofFn f)).length ≤ L * (2 * L + 1) := by
    apply bounded_nat_list_encode_length_le
    · rw [List.length_ofFn]; omega
    · intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      have := hf i
      omega
  have ha := col a (fun i => (h i).1.trans (Nat.le_succ _))
  have hb := col b (fun i => (h i).2.1.trans (Nat.le_succ _))
  have ht := col t (fun i => (h i).2.2)
  have hr := bounded_nat_list_encode_length_le (List.range (n + 1)) L
    (by rw [List.length_range]; omega) (fun x hx => (List.mem_range.mp hx).trans_le (by omega))
  simp only [certificate, PolyRaw.length_encode_prod]
  have : 7 * (L * (2 * L + 1)) + 3 ≤ 100 * (m + 1) ^ 2 := by unfold L; nlinarith
  omega

/-- **NO-WAIT OPEN SHOP `O2|p_ij=1;chains;no-wait|ΣT_i` belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem o2UnitChainsNoWaitTotalTardiness_mem_NP :
    o2UnitChainsNoWaitTotalTardinessDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_list polyCanonical_nat
  have dn := polyDecodable_list polyDecodable_nat
  have ce := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have de := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  refine mem_NP_of_polyRaw
    (polyCanonical_prod cn (polyCanonical_prod ce polyCanonical_nat))
    (polyDecodable_prod dn (polyDecodable_prod de polyDecodable_nat))
    (polyCanonical_prod cn (polyCanonical_prod cn (polyCanonical_prod cn cn)))
    (polyDecodable_prod dn (polyDecodable_prod dn (polyDecodable_prod dn dn)))
    (P := fun x => WellFormed x ∧ O2UnitChainsNoWaitTotalTardinessFeasible x)
    ?_ polyVerify verify_sound (Polynomial.C 100 * (Polynomial.X + 1) ^ 2) ?_
  · intro x
    cases hx : bitDecode (α := F3UnitChainsLateJobsInstance) x <;>
      simp [o2UnitChainsNoWaitTotalTardinessDec, hx]
  · rintro ⟨ds, edges, k⟩ ⟨hw, hf⟩
    obtain ⟨a, b, t, h, hb⟩ := compact hw hf
    have hn := (PolyRaw.length_le_encode_list ds).trans
      (PolyRaw.length_encode_fst_le (ds, edges, k))
    exact ⟨certificate a b t, verify_complete h, by simpa using short hn hb⟩

end MetaMathlibExt.Complexity.NPComplete.O2UnitChainsNoWaitTotalTardiness
