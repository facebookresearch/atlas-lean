/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DeterministicMechanismDesignDominantStrategiesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# DETERMINISTIC MECHANISM DESIGN WITH DOMINANT STRATEGIES (two agents) belongs to NP

This module proves `deterministicMechanismDesignDominantStrategies_mem_NP`: the two-agent decision
problem `deterministicMechanismDesignDominantStrategiesDec` belongs to `Cslib.Complexity.NP`.

A certificate is a table of outcomes, with one row for each type `θ₁` of agent 1 and one entry for
each type `θ₂` of agent 2. The verifier checks that the instance is well formed, that every entry it
reads is one of the `m` outcomes, that no misreport helps either agent, and that the expected
objective of the table is at least the goal. For a well-formed instance with a dominant-strategy
mechanism that attains the goal, the certificate built here is the table of such a mechanism.

Sums of rational numbers are computed over the product of their denominators, and comparisons are
reduced by clearing positive denominators, so the verifier only uses natural-number arithmetic.
Membership follows from the shared theorem `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw`
on verifiers of decoded instances and certificates.

## References

* [V. Conitzer and T. Sandholm, *Complexity of Mechanism Design*
  (Definitions 1-3 and 5, Theorem 1, pp. 3-4)][conitzer2002mechanism]
-/

namespace MetaMathlibExt.Complexity.NPComplete.DeterministicMechanismDesignDominantStrategies

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open QuadraticProgramming (RatCode ratVal)

/-! ### Rational arithmetic on natural numbers -/

-- The test `ratVal r₁ ≤ ratVal r₂`, for positive denominators.
private def ratLe (r₁ r₂ : RatCode) : Bool :=
  decide (r₁.1.1 * r₂.2 + r₂.1.2 * r₁.2 ≤ r₂.1.1 * r₁.2 + r₁.1.2 * r₂.2)

private theorem ratLe_iff {r₁ r₂ : RatCode} (h₁ : 0 < r₁.2) (h₂ : 0 < r₂.2) :
    ratLe r₁ r₂ = true ↔ ratVal r₁ ≤ ratVal r₂ := by
  rw [ratLe, decide_eq_true_eq, ratVal, ratVal,
    div_le_div_iff₀ (Nat.cast_pos.mpr h₁) (Nat.cast_pos.mpr h₂), ← Nat.cast_le (α := ℚ)]
  push_cast
  constructor <;> intro h <;> linarith

-- The sum of a list of rationals with positive denominators, over the product of the denominators.
private def ratSum (l : List RatCode) : RatCode :=
  (((l.map fun r => r.1.1 * ((l.map Prod.snd).prod / r.2)).sum,
    (l.map fun r => r.1.2 * ((l.map Prod.snd).prod / r.2)).sum), (l.map Prod.snd).prod)

private theorem ratSum_den_pos {l : List RatCode} (hl : ∀ r ∈ l, 0 < r.2) : 0 < (ratSum l).2 :=
  List.prod_pos (by simpa using fun d a b h => hl ((a, b), d) h)

private theorem ratVal_ratSum {l : List RatCode} (hl : ∀ r ∈ l, 0 < r.2) :
    ratVal (ratSum l) = (l.map ratVal).sum := by
  have hK := ratSum_den_pos hl
  have hd : ∀ r ∈ l, r.2 ∣ (ratSum l).2 := fun r hr =>
    List.dvd_prod (List.mem_map_of_mem hr)
  change ((((l.map fun r => r.1.1 * ((ratSum l).2 / r.2)).sum : ℕ) : ℚ) -
    ((l.map fun r => r.1.2 * ((ratSum l).2 / r.2)).sum : ℕ)) / (ratSum l).2 = _
  generalize (ratSum l).2 = K at hK hd
  have hK' : (K : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  induction l with
  | nil => simp
  | cons r l ih =>
    have hr : (r.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hl r (by simp)).ne'
    simp only [List.map_cons, List.sum_cons]
    rw [← ih (fun x hx => hl x (by simp [hx])) (fun x hx => hd x (by simp [hx])), ratVal]
    have hc : ((K / r.2 : ℕ) : ℚ) * r.2 = K := by
      exact_mod_cast Nat.div_mul_cancel (hd r (by simp))
    push_cast
    field_simp
    linear_combination ((r.1.1 : ℚ) - r.1.2) * hc

/-! ### The check on decoded instances -/

private def agentOk (m : ℕ) (a : AgentData) : Bool :=
  (a.1.all fun q => decide (0 < q.2)) &&
  ratLe (ratSum (a.1.map fun q => ((q.1, 0), q.2))) ((1, 0), 1) &&
  ratLe ((1, 0), 1) (ratSum (a.1.map fun q => ((q.1, 0), q.2))) &&
  decide (a.2.length = a.1.length) &&
  a.2.all fun row => decide (row.length = m) && row.all fun r => decide (0 < r.2)

private def instanceOk (i : DeterministicMechanismDesignDominantStrategiesInstance) : Bool :=
  agentOk i.1 i.2.1 && agentOk i.1 i.2.2.1 && decide (i.2.2.2.1.length = i.2.1.1.length) &&
  (i.2.2.2.1.all fun row => decide (row.length = i.2.2.1.1.length) &&
    row.all fun col => decide (col.length = i.1) && col.all fun r => decide (0 < r.2)) &&
  decide (0 < i.2.2.2.2.2)

-- The outcome that the table `T` assigns to the types `θ₁` and `θ₂`.
private def entry (T : List (List ℕ)) (θ₁ θ₂ : ℕ) : ℕ := (T.getD θ₁ []).getD θ₂ 0

private def utilityCode (a : AgentData) (θ o : ℕ) : RatCode := (a.2.getD θ []).getD o ((0, 0), 1)

-- The term of the expected objective of the table `T` at the types `θ₁` and `θ₂`.
private def term (i : DeterministicMechanismDesignDominantStrategiesInstance) (T : List (List ℕ))
    (θ₁ θ₂ : ℕ) : RatCode :=
  let p := i.2.1.1.getD θ₁ (0, 1)
  let q := i.2.2.1.1.getD θ₂ (0, 1)
  let r := ((i.2.2.2.1.getD θ₁ []).getD θ₂ []).getD (entry T θ₁ θ₂) ((0, 0), 1)
  ((p.1 * q.1 * r.1.1, p.1 * q.1 * r.1.2), p.2 * q.2 * r.2)

private def terms (i : DeterministicMechanismDesignDominantStrategiesInstance) (T : List (List ℕ)) :
    List RatCode :=
  (List.range i.2.1.1.length).flatMap fun θ₁ => (List.range i.2.2.1.1.length).map (term i T θ₁)

private def check (z : DeterministicMechanismDesignDominantStrategiesInstance × List (List ℕ)) :
    Bool :=
  instanceOk z.1 &&
  ((List.range z.1.2.1.1.length).all fun θ₁ => (List.range z.1.2.2.1.1.length).all fun θ₂ =>
    decide (entry z.2 θ₁ θ₂ < z.1.1) &&
    ((List.range z.1.2.1.1.length).all fun θ₁' =>
      ratLe (utilityCode z.1.2.1 θ₁ (entry z.2 θ₁' θ₂))
        (utilityCode z.1.2.1 θ₁ (entry z.2 θ₁ θ₂))) &&
    (List.range z.1.2.2.1.1.length).all fun θ₂' =>
      ratLe (utilityCode z.1.2.2.1 θ₂ (entry z.2 θ₁ θ₂'))
        (utilityCode z.1.2.2.1 θ₂ (entry z.2 θ₁ θ₂))) &&
  ratLe z.1.2.2.2.2 (ratSum (terms z.1 z.2))

/-! ### The check is polynomial-time -/

section PolyTime

variable {α : Type} [BitstringEncoding α]

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum PolyRaw.listProd

@[local fun_prop]
private theorem polyRaw_ratLe {f g : α → RatCode} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => ratLe (f a) (g a) := by
  unfold ratLe
  fun_prop

@[local fun_prop]
private theorem polyRaw_ratSum {f : α → List RatCode} (hf : PolyRaw f) :
    PolyRaw fun a => ratSum (f a) := by
  unfold ratSum
  fun_prop

@[local fun_prop]
private theorem polyRaw_agentOk {m : α → ℕ} {f : α → AgentData} (hm : PolyRaw m)
    (hf : PolyRaw f) : PolyRaw fun a => agentOk (m a) (f a) := by
  unfold agentOk
  fun_prop

@[local fun_prop]
private theorem polyRaw_entry {T : α → List (List ℕ)} {f g : α → ℕ} (hT : PolyRaw T)
    (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw fun a => entry (T a) (f a) (g a) := by
  unfold entry
  fun_prop

@[local fun_prop]
private theorem polyRaw_utilityCode {u : α → AgentData} {f g : α → ℕ} (hu : PolyRaw u)
    (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw fun a => utilityCode (u a) (f a) (g a) := by
  unfold utilityCode
  fun_prop

private theorem polyRaw_check : PolyRaw check := by
  unfold check instanceOk terms term
  fun_prop

end PolyTime

/-! ### Correctness of the check -/

private theorem agentOk_iff {m : ℕ} {a : AgentData} :
    agentOk m a = true ↔ AgentWellFormed m a := by
  simp only [agentOk, AgentWellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    and_assoc]
  refine and_congr_right fun hd => ?_
  have hl : ∀ r ∈ a.1.map fun q => (((q.1, 0), q.2) : RatCode), 0 < r.2 := by
    rintro _ hr
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    exact hd q hq
  rw [ratLe_iff (ratSum_den_pos hl) Nat.one_pos, ratLe_iff Nat.one_pos (ratSum_den_pos hl),
    ← and_assoc, ← le_antisymm_iff, ratVal_ratSum hl, List.map_map,
    show ratVal ∘ (fun q => (((q.1, 0), q.2) : RatCode)) = probVal by
      ext q; simp [ratVal, probVal], show ratVal ((1, 0), 1) = 1 by simp [ratVal]]

private theorem instanceOk_iff {i : DeterministicMechanismDesignDominantStrategiesInstance} :
    instanceOk i = true ↔ WellFormed i := by
  simp only [instanceOk, WellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    agentOk_iff, and_assoc]

private theorem getD_of_forall_mem {α : Type} {P : α → Prop} {l : List α} {d : α}
    (h : ∀ x ∈ l, P x) (hd : P d) (k : ℕ) : P (l.getD k d) := by
  rcases lt_or_ge k l.length with hk | hk
  · rw [List.getD_eq_getElem _ _ hk]
    exact h _ (List.getElem_mem hk)
  · rwa [List.getD_eq_default _ _ hk]

private theorem utilityCode_den_pos {m : ℕ} {a : AgentData} (h : AgentWellFormed m a) (θ o : ℕ) :
    0 < (utilityCode a θ o).2 :=
  getD_of_forall_mem (P := fun r : RatCode => 0 < r.2)
    (getD_of_forall_mem (P := fun row : List RatCode => ∀ r ∈ row, 0 < r.2)
      (fun row hr => (h.2.2.2 row hr).2) (by simp) θ) Nat.one_pos o

private theorem terms_den_pos {i : DeterministicMechanismDesignDominantStrategiesInstance}
    (h : WellFormed i) (T : List (List ℕ)) : ∀ r ∈ terms i T, 0 < r.2 := by
  intro r hr
  simp only [terms, List.mem_flatMap, List.mem_map] at hr
  obtain ⟨θ₁, -, θ₂, -, rfl⟩ := hr
  have hp := fun (a : AgentData) (ha : AgentWellFormed i.1 a) =>
    getD_of_forall_mem (d := (0, 1)) (P := fun q : ℕ × ℕ => 0 < q.2) ha.1 Nat.one_pos
  exact Nat.mul_pos (Nat.mul_pos (hp _ h.1 θ₁) (hp _ h.2.1 θ₂))
    (getD_of_forall_mem (P := fun r : RatCode => 0 < r.2)
      (getD_of_forall_mem (P := fun col : List RatCode => ∀ r ∈ col, 0 < r.2)
        (getD_of_forall_mem (P := fun row : List (List RatCode) => ∀ col ∈ row, ∀ r ∈ col, 0 < r.2)
          (fun row hr col hc => ((h.2.2.2.1 row hr).2 col hc).2) (by simp) θ₁) (by simp) θ₂)
      Nat.one_pos _)

private theorem sum_terms (i : DeterministicMechanismDesignDominantStrategiesInstance)
    (T : List (List ℕ)) : ((terms i T).map ratVal).sum =
      ∑ θ₁ : Fin i.2.1.1.length, ∑ θ₂ : Fin i.2.2.1.1.length,
        prior i.2.1 θ₁ * prior i.2.2.1 θ₂ * objective i θ₁ θ₂ (entry T θ₁ θ₂) := by
  have hs : ∀ (n : ℕ) (f : ℕ → ℚ), ((List.range n).map f).sum = ∑ j : Fin n, f j := fun n f => by
    rw [← Finset.sum_range]; rfl
  have ht : ∀ θ₁ θ₂, ratVal (term i T θ₁ θ₂) =
      prior i.2.1 θ₁ * prior i.2.2.1 θ₂ * objective i θ₁ θ₂ (entry T θ₁ θ₂) := fun θ₁ θ₂ => by
    simp only [term, ratVal, prior, probVal, objective]
    push_cast
    ring
  simp only [terms, List.flatMap_def, List.map_flatten, List.sum_flatten, List.map_map,
    Function.comp_def, hs, ht]

-- On a table whose entries are the outcomes of a mechanism, the check decides that the instance is
-- well formed and that the mechanism is dominant-strategy and attains the goal.
private theorem check_iff {i : DeterministicMechanismDesignDominantStrategiesInstance}
    {T : List (List ℕ)} (o : Mechanism i) (hT : ∀ (θ₁ : Fin i.2.1.1.length)
      (θ₂ : Fin i.2.2.1.1.length), entry T θ₁ θ₂ = o θ₁ θ₂) :
    check (i, T) = true ↔ WellFormed i ∧ IsDominantStrategyImplementation i o ∧
      ratVal i.2.2.2.2 ≤ expectedObjective i o := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    instanceOk_iff, and_assoc]
  refine and_congr_right fun hw => and_congr ?_ ?_
  · simp only [ratLe_iff (utilityCode_den_pos hw.1 _ _) (utilityCode_den_pos hw.1 _ _),
      ratLe_iff (utilityCode_den_pos hw.2.1 _ _) (utilityCode_den_pos hw.2.1 _ _)]
    constructor
    · intro h
      refine ⟨fun θ₁ θ₁' θ₂ => ?_, fun θ₁ θ₂ θ₂' => ?_⟩
      · simpa only [hT, utility, utilityCode] using (h θ₁ θ₁.2 θ₂ θ₂.2).2.1 θ₁' θ₁'.2
      · simpa only [hT, utility, utilityCode] using (h θ₁ θ₁.2 θ₂ θ₂.2).2.2 θ₂' θ₂'.2
    · intro h θ₁ h₁ θ₂ h₂
      have hT' := hT ⟨θ₁, h₁⟩ ⟨θ₂, h₂⟩
      refine ⟨hT' ▸ (o _ _).2, fun θ₁' h₁' => ?_, fun θ₂' h₂' => ?_⟩
      · rw [hT', hT ⟨θ₁', h₁'⟩ ⟨θ₂, h₂⟩]
        exact h.1 ⟨θ₁, h₁⟩ ⟨θ₁', h₁'⟩ ⟨θ₂, h₂⟩
      · rw [hT', hT ⟨θ₁, h₁⟩ ⟨θ₂', h₂'⟩]
        exact h.2 ⟨θ₁, h₁⟩ ⟨θ₂, h₂⟩ ⟨θ₂', h₂'⟩
  · have hd := terms_den_pos hw T
    rw [ratLe_iff hw.2.2.2.2 (ratSum_den_pos hd), ratVal_ratSum hd, sum_terms, expectedObjective]
    simp only [hT]

private theorem check_sound {i : DeterministicMechanismDesignDominantStrategiesInstance}
    {T : List (List ℕ)} (h : check (i, T) = true) :
    WellFormed i ∧ DeterministicMechanismDesignDominantStrategiesFeasible i := by
  have hlt : ∀ (θ₁ : Fin i.2.1.1.length) (θ₂ : Fin i.2.2.1.1.length), entry T θ₁ θ₂ < i.1 := by
    simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
    exact fun θ₁ θ₂ => (h.1.2 θ₁ θ₁.2 θ₂ θ₂.2).1.1
  have := (check_iff (fun θ₁ θ₂ => ⟨entry T θ₁ θ₂, hlt θ₁ θ₂⟩) fun _ _ => rfl).mp h
  exact ⟨this.1, _, this.2⟩

-- The table of a mechanism.
private def tableOf (i : DeterministicMechanismDesignDominantStrategiesInstance)
    (o : Mechanism i) : List (List ℕ) :=
  List.ofFn fun θ₁ => List.ofFn fun θ₂ => (o θ₁ θ₂ : ℕ)

private theorem entry_tableOf {i : DeterministicMechanismDesignDominantStrategiesInstance}
    (o : Mechanism i) (θ₁ : Fin i.2.1.1.length) (θ₂ : Fin i.2.2.1.1.length) :
    entry (tableOf i o) θ₁ θ₂ = o θ₁ θ₂ := by
  simp [entry, tableOf]

private theorem length_tableOf_le (i : DeterministicMechanismDesignDominantStrategiesInstance)
    (o : Mechanism i) : (bitEncode (tableOf i o)).length ≤
      (bitEncode i).length * (2 * ((bitEncode i).length * (2 * (bitEncode i).length + 1)) + 1) := by
  have hm := PolyRaw.length_encode_fst_le i
  have h₁ := (PolyRaw.length_le_encode_list i.2.1.1).trans <|
    (PolyRaw.length_encode_fst_le i.2.1).trans <| (PolyRaw.length_encode_fst_le i.2).trans <|
      PolyRaw.length_encode_snd_le i
  have h₂ := (PolyRaw.length_le_encode_list i.2.2.1.1).trans <|
    (PolyRaw.length_encode_fst_le i.2.2.1).trans <| (PolyRaw.length_encode_fst_le i.2.2).trans <|
      (PolyRaw.length_encode_snd_le i.2).trans <| PolyRaw.length_encode_snd_le i
  refine (PolyRaw.length_encode_list_le _
    ((bitEncode i).length * (2 * (bitEncode i).length + 1)) fun row hr => ?_).trans ?_
  · obtain ⟨θ₁, rfl⟩ := List.mem_ofFn.mp hr
    refine (PolyRaw.length_encode_list_le _ (bitEncode i).length fun n hn => ?_).trans ?_
    · obtain ⟨θ₂, rfl⟩ := List.mem_ofFn.mp hn
      exact (PolyRaw.length_encode_nat_mono (o θ₁ θ₂).2.le).trans hm
    · rw [List.length_ofFn]
      exact Nat.mul_le_mul_right _ h₂
  · rw [tableOf, List.length_ofFn]
    exact Nat.mul_le_mul_right _ h₁

/-! ### Membership in NP -/

/-- **DETERMINISTIC MECHANISM DESIGN WITH DOMINANT STRATEGIES (two agents) belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem deterministicMechanismDesignDominantStrategies_mem_NP :
    deterministicMechanismDesignDominantStrategiesDec ∈ Cslib.Complexity.NP := by
  classical
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cr : PolyCanonical (List RatCode) :=
    polyCanonical_list (polyCanonical_prod (polyCanonical_prod cn cn) cn)
  have dr : PolyDecodable (List RatCode) :=
    polyDecodable_list (polyDecodable_prod (polyDecodable_prod dn dn) dn)
  have ca : PolyCanonical AgentData :=
    polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) (polyCanonical_list cr)
  have da : PolyDecodable AgentData :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) (polyDecodable_list dr)
  refine mem_NP_of_polyRaw
    (polyCanonical_prod cn (polyCanonical_prod ca (polyCanonical_prod ca (polyCanonical_prod
      (polyCanonical_list (polyCanonical_list cr))
      (polyCanonical_prod (polyCanonical_prod cn cn) cn)))))
    (polyDecodable_prod dn (polyDecodable_prod da (polyDecodable_prod da (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list dr))
      (polyDecodable_prod (polyDecodable_prod dn dn) dn)))))
    (polyCanonical_list (polyCanonical_list cn)) (polyDecodable_list (polyDecodable_list dn))
    (P := fun i => WellFormed i ∧ DeterministicMechanismDesignDominantStrategiesFeasible i)
    (fun x => ?_) polyRaw_check (fun _ _ h => check_sound h)
    (.X * (2 * (.X * (2 * .X + 1)) + 1)) fun i ⟨hw, o, h⟩ => ⟨tableOf i o, ?_, ?_⟩
  · unfold deterministicMechanismDesignDominantStrategiesDec
    cases bitDecode (α := DeterministicMechanismDesignDominantStrategiesInstance) x <;> simp
  · exact (check_iff o (entry_tableOf o)).mpr ⟨hw, h⟩
  · simpa using length_tableOf_le i o

end MetaMathlibExt.Complexity.NPComplete.DeterministicMechanismDesignDominantStrategies
