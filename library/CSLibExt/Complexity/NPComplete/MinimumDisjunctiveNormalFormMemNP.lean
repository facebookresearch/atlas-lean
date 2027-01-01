/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumDisjunctiveNormalFormDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# MINIMUM DISJUNCTIVE NORMAL FORM belongs to NP

A certificate for an instance `(n, A, K)` is a DNF expression `E`. The check `check` on decoded
values asks that the instance is well formed, that `E` has at most `K` distinct disjuncts, all over
the variables `u₀, …, u_{n-1}`, that every listed truth assignment satisfies some disjunct, and that
every disjunct `t` of `E` is satisfied by some listed truth assignment and is closed under flips: a
listed truth assignment that satisfies `t`, with the value of a variable `uₓ` (`x < n`) that does
not occur in `t` negated, is again listed. The check never lists the truth assignments that satisfy
a disjunct.

* `mem_of_flips`: if some row of `A` satisfies a disjunct `t`, and negating any entry whose variable
  does not occur in `t` maps the rows of `A` that satisfy `t` to rows of `A`, then every truth
  assignment that satisfies `t` and has the length of that row is a row of `A`.
* `check_sound`: a passing certificate gives a well-formed feasible instance.
* `check_complete`: a well-formed feasible instance, encoded in `L` bits, has a passing certificate
  of encoded length at most `16 L³ + 20 L² + L`. The proof takes, for each listed truth assignment,
  a disjunct that it satisfies from a DNF expression witnessing feasibility, and removes the
  repeated literals.
* `minimumDisjunctiveNormalForm_mem_NP`: MINIMUM DISJUNCTIVE NORMAL FORM belongs to NP.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumDisjunctiveNormalForm

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_bool length_bitEncode_le_of_mem
  length_bitEncode_list_le length_bitEncode_prod length_le_length_bitEncode size_le_self)

/-! ### The check on decoded values -/

/-- The truth assignment `a` satisfies the disjunct `t`: `a.getD x false = b` for each literal
`(x, b)` of `t`. -/
private def sat (a : List Bool) (t : List (ℕ × Bool)) : Bool :=
  t.all fun l => decide (a.getD l.1 false = l.2)

/-- Some row of `A` satisfies the disjunct `t`, and for every row `s` of `A` that satisfies `t` and
every index `x` of `s` whose variable does not occur in `t`, the row `s` with its entry at `x`
negated is a row of `A`. -/
private def termOk (A : List (List Bool)) (t : List (ℕ × Bool)) : Bool :=
  (A.any fun s => sat s t) && A.all fun s => !sat s t || (List.range s.length).all fun x =>
    (t.any fun l => decide (l.1 = x)) || decide (s.set x (!s.getD x false) ∈ A)

/-- The check on a decoded instance `(n, A, K)` and a DNF expression `E`: the instance is well
formed, `E` has at most `K` distinct disjuncts, all their variables are below `n`, every row of `A`
satisfies some disjunct, and every disjunct passes `termOk A`. -/
private def check (z : MinimumDisjunctiveNormalFormInstance × List (List (ℕ × Bool))) : Bool :=
  (z.1.2.1.all fun a => decide (a.length = z.1.1)) && decide (0 < z.1.2.2) &&
    decide (z.2.dedup.length ≤ z.1.2.2) && (z.2.all fun t => t.all fun l => decide (l.1 < z.1.1)) &&
    (z.1.2.1.all fun a => z.2.any fun t => sat a t) && z.2.all fun t => termOk z.1.2.1 t

attribute [local fun_prop] PolyRaw.le in
private theorem polyRaw_check : PolyRaw check := by
  unfold check termOk sat
  simp only [List.set_eq_take_append_cons_drop]
  fun_prop

/-! ### Soundness and completeness -/

private theorem sat_iff {a : List Bool} {t : List (ℕ × Bool)} :
    sat a t = true ↔ ∀ l ∈ t, a.getD l.1 false = l.2 := by
  simp only [sat, List.all_eq_true, decide_eq_true_eq]

private theorem termOk_iff {A : List (List Bool)} {t : List (ℕ × Bool)} :
    termOk A t = true ↔ (∃ s ∈ A, sat s t = true) ∧ ∀ s ∈ A, sat s t = true →
      ∀ x < s.length, (∀ l ∈ t, l.1 ≠ x) → s.set x (!s.getD x false) ∈ A := by
  simp only [termOk, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, List.mem_range, ← Bool.not_eq_true, or_iff_not_imp_left,
    not_not, not_exists, not_and, ne_eq]

/-- **Flipping free variables reaches every satisfying truth assignment.** Let the row `s₀` of `A`
satisfy the disjunct `t`, and let every row `s` of `A` that satisfies `t`, with its entry negated at
any index `x < |s|` whose variable does not occur in `t`, again be a row of `A`. Then every truth
assignment that satisfies `t` and has the length of `s₀` is a row of `A`. -/
private theorem mem_of_flips {A : List (List Bool)} {t : List (ℕ × Bool)} {s₀ m : List Bool}
    (hs₀ : s₀ ∈ A) (hs₀t : sat s₀ t = true) (hflip : ∀ s ∈ A, sat s t = true →
      ∀ x < s.length, (∀ l ∈ t, l.1 ≠ x) → s.set x (!s.getD x false) ∈ A)
    (hm : m.length = s₀.length) (hmt : sat m t = true) : m ∈ A := by
  rw [sat_iff] at hmt
  suffices h : ∀ k ≤ m.length, ∃ s ∈ A, sat s t = true ∧ s.length = m.length ∧
      ∀ x < k, s.getD x false = m.getD x false by
    obtain ⟨s, hs, -, hl, he⟩ := h _ le_rfl
    convert hs
    exact List.ext_getElem hl.symm fun x _ _ => by grind
  intro k hk
  induction k with
  | zero => exact ⟨s₀, hs₀, hs₀t, hm.symm, by simp⟩
  | succ k ih =>
    obtain ⟨s, hs, hst, hl, he⟩ := ih (by omega)
    by_cases h : s.getD k false = m.getD k false
    · exact ⟨s, hs, hst, hl, fun x hx => by grind⟩
    · rw [sat_iff] at hst
      refine ⟨_, hflip s hs (sat_iff.2 hst) k (by omega) fun l hl he => h (by
        rw [← he, hst l hl, hmt l hl]), sat_iff.2 fun l hl => ?_, by simpa using hl, fun x hx => ?_⟩
      · have := hmt l hl
        have := hst l hl
        grind
      · grind

/-- **Soundness.** If the check accepts an instance `i = (n, A, K)` and a DNF expression, then `i`
is well formed and has a DNF expression with at most `K` disjuncts over `u₀, …, u_{n-1}` that is
true at a truth assignment of length `n` exactly when the assignment is a row of `A`. -/
private theorem check_sound {i : MinimumDisjunctiveNormalFormInstance} {E : List (List (ℕ × Bool))}
    (h : check (i, E) = true) : WellFormed i ∧ MinimumDisjunctiveNormalFormFeasible i := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq,
    termOk_iff] at h
  obtain ⟨⟨⟨⟨⟨hlen, hK⟩, hEK⟩, hvars⟩, hcover⟩, hterms⟩ := h
  refine ⟨⟨hlen, hK⟩, E.dedup, hEK, fun t ht => hvars t (List.mem_dedup.1 ht),
    fun a ha => ⟨?_, fun haA => ?_⟩⟩
  · rintro ⟨t, ht, hat⟩
    obtain ⟨⟨s₀, hs₀, hs₀t⟩, hflip⟩ := hterms t (List.mem_dedup.1 ht)
    exact mem_of_flips hs₀ hs₀t hflip (ha.trans (hlen s₀ hs₀).symm) (sat_iff.2 hat)
  · obtain ⟨t, ht, hat⟩ := hcover a haA
    exact ⟨t, List.mem_dedup.2 ht, sat_iff.1 hat⟩

/-- **Completeness.** If an instance `i = (n, A, K)` is well formed and feasible, then the check
accepts `i` with some DNF expression whose encoding has at most `16 L³ + 20 L² + L` bits, where `L`
is the length of the encoding of `i`. -/
private theorem check_complete {i : MinimumDisjunctiveNormalFormInstance} (hw : WellFormed i)
    (hf : MinimumDisjunctiveNormalFormFeasible i) : ∃ E, check (i, E) = true ∧
      (bitEncode E).length ≤
        16 * (bitEncode i).length ^ 3 + 20 * (bitEncode i).length ^ 2 + (bitEncode i).length := by
  obtain ⟨n, A, K⟩ := i
  obtain ⟨hlen, hK⟩ := hw
  obtain ⟨E, hE, hvars, hsem⟩ := hf
  dsimp only at hlen hK hE hvars hsem
  choose! f hfE hf using fun a (ha : a ∈ A) => (hsem a (hlen a ha)).2 ha
  have hsat (a t) : sat a (List.dedup t) = true ↔ ∀ l ∈ t, a.getD l.1 false = l.2 := by
    simp only [sat_iff, List.mem_dedup]
  refine ⟨A.map fun a => (f a).dedup, ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq,
      termOk_iff, List.forall_mem_map, hsat, List.mem_dedup]
    refine ⟨⟨⟨⟨⟨hlen, hK⟩, ?_⟩, fun a ha => hvars _ (hfE a ha)⟩,
      fun a ha => ⟨_, List.mem_map_of_mem ha, (hsat a _).2 (hf a ha)⟩⟩,
      fun a ha => ⟨⟨a, ha, hf a ha⟩, fun s hs hst x hx hocc => ?_⟩⟩
    · refine (List.subperm_of_subset (List.nodup_dedup _) fun t ht => ?_).length_le.trans
        ((List.length_map List.dedup).trans_le hE)
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 ht)
      exact List.mem_map_of_mem (hfE a ha)
    · refine (hsem _ (by rw [List.length_set, hlen s hs])).1 ⟨f a, hfE a ha, fun l hl => ?_⟩
      have := hst l hl
      have := hocc l hl
      grind
  · set L := (bitEncode (n, A, K)).length with hL
    simp only [length_bitEncode_prod] at hL
    refine (length_bitEncode_list_le (m := 2 * L * (4 * L + 5)) fun t ht => ?_).trans
      ((Nat.mul_le_mul_right _ (?_ : _ ≤ L)).trans_eq (by ring))
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ht
      have hlit (l) (hl : l ∈ (f a).dedup) : l.1 < n :=
        hvars _ (hfE a ha) l (List.mem_dedup.1 hl)
      have hn : n ≤ L := by
        have := length_bitEncode_le_of_mem ha
        have := length_le_length_bitEncode a
        have := hlen a ha
        omega
      refine (length_bitEncode_list_le (m := 2 * L + 2) fun l hl => ?_).trans
        (Nat.mul_le_mul ?_ (by omega))
      · have := hlit l hl
        have := size_le_self l.1
        rw [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode, length_bitEncode_bool]
        omega
      · have hsub : (f a).dedup ⊆ List.range n ×ˢ [false, true] := fun ⟨x, b⟩ hl => by
          simpa using hlit _ hl
        refine (List.subperm_of_subset (List.nodup_dedup _) hsub).length_le.trans ?_
        rw [List.length_product, List.length_range]
        change n * 2 ≤ _
        omega
    · have := length_le_length_bitEncode A
      rw [List.length_map]
      omega

/-- **MINIMUM DISJUNCTIVE NORMAL FORM belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem minimumDisjunctiveNormalForm_mem_NP :
    minimumDisjunctiveNormalFormDec ∈ Cslib.Complexity.NP := by
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ MinimumDisjunctiveNormalFormFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod
      (polyCanonical_list (polyCanonical_list polyCanonical_bool)) polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list polyDecodable_bool)) polyDecodable_nat))
    (polyCanonical_list (polyCanonical_list (polyCanonical_prod polyCanonical_nat
      polyCanonical_bool)))
    (polyDecodable_list (polyDecodable_list (polyDecodable_prod polyDecodable_nat
      polyDecodable_bool)))
    (fun x => ?_) polyRaw_check (fun _ _ => check_sound)
    (16 * .X ^ 3 + 20 * .X ^ 2 + .X) fun i hi => ?_
  · cases hx : bitDecode (α := MinimumDisjunctiveNormalFormInstance) x <;>
      simp [minimumDisjunctiveNormalFormDec, hx]
  · simpa using check_complete hi.1 hi.2

end MetaMathlibExt.Complexity.NPComplete.MinimumDisjunctiveNormalForm
