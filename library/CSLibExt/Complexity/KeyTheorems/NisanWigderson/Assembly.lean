/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.NisanWigderson.Defs
public import CSLibExt.Complexity.KeyTheorems.NisanWigderson.Assembly.Arithmetic
public import CSLibExt.Complexity.KeyTheorems.NisanWigderson.Assembly.SeedList
import CSLibExt.Computability.Complexity.BoolClosure
import MathlibExt.Computability.TuringMachine.Composition

/-!
# BPP = P from the components of the Nisan–Wigderson derandomization

We assemble the derandomization of BPP from a function in E that requires exponential-size
circuits. The components are taken as hypotheses: polynomial-time functions have
polynomial-size circuits; truth tables of a function in E at lengths $O(\log n)$ are computable in
polynomial time; the Nisan–Wigderson reconstruction (a distinguisher for the generator yields a
circuit predicting the hard function); the majority vote over a polynomial-time list of seeds
decides a problem in P, and P is contained in BPP; the seed list is polynomial-time; the greedy
construction of designs; and the amplification of worst-case hardness to average-case hardness.

From these, a problem in BPP with verifier $R$ and $p(n)$ random bits is decided by the majority
vote of $R(x, \cdot)$ over the outputs of the Nisan–Wigderson generator built from the amplified
truth table of the hard function at length $\Theta(\log n)$, over all $2^{O(\log n)}$ seeds.

## References

* [S. Vadhan, *Pseudorandomness* (§7.1.2, Theorem 7.5; §7.4.2, Theorem 7.19 and Corollary 7.20;
  §7.6.4, Corollary 7.64)][vadhan2012pseudorandomness]
* [S. Arora and B. Barak, *Computational Complexity: A Modern Approach* (§16.1,
  Theorem 16.10)][arora2007complexity]
-/

public section

namespace MetaMathlibExt.Complexity.KeyTheorems.NisanWigderson

open Cslib.Complexity.Classes MetaMathlibExt.ComplexityTheory Cslib.Complexity.NisanWigderson
  Cslib.Complexity.NisanWigderson.Assembly Cslib.NisanWigdersonDesign

set_option autoImplicit false

-- A list of length `n` is the list of its first `n` entries.
private theorem ofFn_getD_of_length {n : ℕ} {y : List Bool} (hy : y.length = n) :
    List.ofFn (fun i : Fin n => y.getD (i : ℕ) false) = y := by
  subst hy
  apply List.ext_getElem (by simp)
  intro i _ h₂
  simp [List.getD_eq_getElem?_getD]

/-- **BPP = P from the components of the Nisan–Wigderson derandomization.** Assume that
polynomial-time functions have polynomial-size circuits; that the truth tables of a function in
E at lengths $K(\lfloor \log_2 n \rfloor + 1) + K_0$ are computable in polynomial time; the
Nisan–Wigderson reconstruction bound: a circuit of size $s$ on $m$ inputs distinguishes the
generator built from an $(d, \ell, a)$-design and a function $g$ on $\ell$ bits from uniform by
more than $\varepsilon$ only if some circuit of size $s + c_0 m (2^a + 1)$ agrees with $g$ on more
than a $1/2 + \varepsilon/m$ fraction of inputs; that a majority vote of a polynomial-time
verifier over a polynomial-time list of seeds decides a problem in P, and that P is contained in
BPP; that the seed list is computable in polynomial time; that the greedy design is a design with
$\lfloor 2^{a/10} \rfloor$ blocks; and that worst-case hardness $2^\ell \le |C|^c$ amplifies, in
polynomial time, to average-case hardness at length $A(\ell + 1)$. Then the existence of a
function in E requiring circuits of size $2^{n/c}$ implies that BPP equals P. -/
public theorem nisan_wigderson_of_components
    (H2 : ∀ {R : List Bool × List Bool → Bool}, IsPolyTime R →
      ∃ q : Polynomial ℕ, ∀ (x : List Bool) (m : ℕ), ∃ C : List (ACGate m),
        IsCircuit C ∧ C.length ≤ q.eval (x.length + m) ∧ Computes C (fun r => R (x, List.ofFn r)))
    (H3 : ∀ {f : List Bool → Bool}, f ∈ Cslib.Complexity.Classes.E → ∀ (K K₀ : ℕ),
      IsPolyTime (fun x : List Bool => truthTable f (K * (Nat.log 2 x.length + 1) + K₀)))
    (H4 : ∃ c₀ : ℕ, ∀ (ℓ d m a s : ℕ) (S : Fin m → Fin ℓ → Fin d),
      0 < m → (∀ i, Function.Injective (S i)) →
      (∀ i j, i ≠ j → (Finset.univ.image (S i) ∩ Finset.univ.image (S j)).card ≤ a) →
      ∀ (g : (Fin ℓ → Bool) → Bool) (ε : ℚ),
        (∀ C : List (ACGate ℓ), IsCircuit C → C.length ≤ s + c₀ * m * (2 ^ a + 1) →
          (agreeCount C g : ℚ) ≤ (1 / 2 + ε / m) * 2 ^ ℓ) →
        ∀ D : List (ACGate m), IsCircuit D → D.length ≤ s →
          |(acceptCount D (nwGen S g) : ℚ) / 2 ^ d -
            (acceptCount (d := m) D id : ℚ) / 2 ^ m| ≤ ε)
    (H5 : ∀ {L : DecisionProblem} {R : List Bool × List Bool → Bool}, IsPolyTime R →
      ∀ {gen : List Bool → List (List Bool)}, IsPolyTime gen →
      (∀ x, L x = decide ((gen x).length ≤ 2 * ((gen x).filter fun y => R (x, y)).length)) →
      L ∈ MetaMathlibExt.ComplexityTheory.P)
    (H5b : MetaMathlibExt.ComplexityTheory.P ⊆ Cslib.Complexity.Classes.BPP)
    (H7 : ∀ (α D : ℕ) (p : Polynomial ℕ),
      IsPolyTime (fun xt : List Bool × List Bool => seedList α D p xt.1 xt.2))
    (H8 : ∀ {ℓ n a : ℕ}, 0 < n → 0 < a → a < n → 10 * n ^ 2 < a * ℓ →
      IsDesign ℓ n a (greedyDesign ℓ n a) ∧ (greedyDesign ℓ n a).length = Nat.nthRoot 10 (2 ^ a))
    (HA : ∀ (c : ℕ), 0 < c → ∃ (A ℓ₀ : ℕ) (amp : List Bool → List Bool), 0 < A ∧ IsPolyTime amp ∧
      ∀ ℓ, ℓ₀ ≤ ℓ → ∀ f : List Bool → Bool,
        (amp (truthTable f ℓ)).length = 2 ^ (A * (ℓ + 1)) ∧
        ((∀ C : List (ACGate ℓ), IsCircuit C → Computes C (fun a => f (List.ofFn a)) →
            2 ^ ℓ ≤ C.length ^ c) →
          ∀ C : List (ACGate (A * (ℓ + 1))), IsCircuit C → C.length ≤ 2 ^ (ℓ / A) →
            (agreeCount C (ofTable (A * (ℓ + 1)) (amp (truthTable f ℓ))) : ℚ) ≤
              (1 / 2 + 1 / 2 ^ (ℓ / A)) * 2 ^ (A * (ℓ + 1)))) :
    (∃ f : List Bool → Bool, f ∈ E ∧ ∃ c : ℕ, 0 < c ∧
      ∀ n : ℕ, ∀ C : List (ACGate n), WellFormedCircuit C → IsModFree C →
        (∀ x : List Bool, x.length = n →
          (circuitEval C (fun i => x.getD (i : ℕ) false)).getLast? = some (f x)) →
            C.length ^ c ≥ 2 ^ n) →
      BPP = MetaMathlibExt.ComplexityTheory.P := by
  rintro ⟨f, hfE, c, hc, hhard⟩
  refine Set.Subset.antisymm ?_ H5b
  rintro L ⟨p, R, hR, hL⟩
  obtain ⟨A, ℓ₀, amp, hA, hamp, hampspec⟩ := HA c hc
  obtain ⟨q, hq⟩ := H2 hR
  obtain ⟨c₀, hW4⟩ := H4
  obtain ⟨ep, hep⟩ := exists_eval_le_two_pow p
  obtain ⟨es, hes⟩ := exists_eval_le_two_pow (q.comp (Polynomial.X + p))
  obtain ⟨α, Dc, K, K₀, hK⟩ := exists_nw_constants ep es c₀ A ℓ₀ hA
  -- The hardness hypothesis, in the form used by the amplification.
  have hwc : ∀ (ℓ : ℕ) (C : List (ACGate ℓ)), IsCircuit C →
      Computes C (fun a => f (List.ofFn a)) → 2 ^ ℓ ≤ C.length ^ c := by
    intro ℓ C hC hcomp
    refine hhard ℓ C hC.1 hC.2 fun y hy => ?_
    have h := hcomp (fun i => y.getD (i : ℕ) false)
    dsimp only at h
    rwa [ofFn_getD_of_length hy] at h
  refine @H5 L R hR
    (fun x => seedList α Dc p x (amp (truthTable f (A * K * (Nat.log 2 x.length + 1) + A * K₀))))
    ?_ ?_
  · -- The seed list is computable in polynomial time.
    have h1 := H3 hfE (A * K) (A * K₀)
    have h2 := IsPolyTime.comp h1 hamp
    have h3 := IsPolyTime.map_fst h2
    have h4 := IsPolyTime.comp
      (IsPolyTime.comp isPolyTime_dup h3)
      isPolyTime_swap
    exact IsPolyTime.comp h4 (H7 α Dc p)
  · intro x
    have hLpos : 0 < Nat.log 2 x.length + 1 := Nat.succ_pos _
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hK (Nat.log 2 x.length + 1) hLpos
    by_cases hm : p.eval x.length = 0
    · exact seedList_majority_zero hm (hL x)
    · obtain ⟨C, hC, hCs, hCR⟩ := hq x (p.eval x.length)
      have hs : q.eval (x.length + p.eval x.length) ≤ 2 ^ (es * (Nat.log 2 x.length + 1)) := by
        have := hes x.length
        simpa [Polynomial.eval_comp] using this
      obtain ⟨hroot, hsize, h7⟩ := h6 _ _ (hep x.length) hs
      obtain ⟨hlen, havg⟩ := hampspec _ h1 f
      refine seedList_majority (s := q.eval (x.length + p.eval x.length)) hW4 H8 hlen
        (Nat.pos_of_ne_zero hm) h3 h4 h5 hroot ?_ C hC hCs hCR (hL x)
      intro C' hC' hC's
      refine (havg (hwc _) C' hC' (by rw [h2]; exact hC's.trans hsize)).trans ?_
      have h7m : (0 : ℚ) < 7 * ((p.eval x.length : ℕ) : ℚ) := by
        exact_mod_cast Nat.mul_pos (by norm_num) (Nat.pos_of_ne_zero hm)
      have key : (1 : ℚ) / 2 ^ ((A * K * (Nat.log 2 x.length + 1) + A * K₀) / A) ≤
          1 / 7 / ((p.eval x.length : ℕ) : ℚ) := by
        rw [h2, div_div]
        apply one_div_le_one_div_of_le h7m
        exact_mod_cast h7
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end MetaMathlibExt.Complexity.KeyTheorems.NisanWigderson
