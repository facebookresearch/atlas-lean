/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.NisanWigderson.Amplification.WorstToMild
public import CSLibExt.Computability.Complexity.NisanWigderson.Amplification.EncoderPolyTime
public import CSLibExt.Computability.Complexity.NisanWigdersonDesignSpec

/-!
# Worst-case to average-case hardness amplification

For every $c > 0$ there are $A > 0$, a threshold $\ell_0$ and a polynomial-time encoder with the
following property for every $\ell \ge \ell_0$ (and only for such sufficiently large $\ell$). The
encoder maps the truth table of every function $f$ on $\ell$ bits to the truth table of a function
$g$ on exactly $A(\ell + 1)$ bits such that, if every well-formed mod-free circuit $C$ computing $f$
satisfies $|C|^c \ge 2^\ell$, then every well-formed mod-free circuit with at most
$2^{\lfloor \ell/A \rfloor}$ gates agrees with $g$ on at most a
$1/2 + 2^{-\lfloor \ell/A \rfloor}$ fraction of the inputs (`hardness_amplification`).

The encoder takes the low-degree extension of $f$ over a prime field, so that a circuit erring
rarely on one bit of the extension yields, by interpolation on random lines, a circuit computing
$f$ everywhere (worst-case to mild hardness), and then the derandomized XOR of that bit function
over a combinatorial design and a pairwise-independent hash (mild to strong hardness).

Vadhan's notes (§7.9, pp. 281–282) credit pseudorandom generators from worst-case hardness through
such extensions to Babai, Fortnow, Nisan and Wigderson, and the first proof that BPP = P when E
requires exponential-size circuits, which used derandomized versions of the XOR lemma, to
Impagliazzo and Wigderson.

## References

* [S. Vadhan, *Pseudorandomness* (§7.5.2, Lemma 7.48; §7.5.3, Theorem 7.52; §7.9, pp. 281–282;
  §8.2.3, p. 298)][vadhan2012pseudorandomness]
* [S. Arora and B. Barak, *Computational Complexity: A Modern Approach* (§17.2, Theorem 17.2;
  §17.6, Theorem 17.24)][arora2007complexity]
-/

@[expose] public section

namespace Cslib.Complexity.NisanWigderson

open Cslib.Complexity.Classes MetaMathlibExt.ComplexityTheory Amplification

set_option autoImplicit false

/-- **Hardness amplification.** For every $c > 0$ there are $A > 0$, $\ell_0$ and a
polynomial-time map $\mathrm{amp}$ on bit lists such that for all $\ell \ge \ell_0$ and every $f$,
the list $\mathrm{amp}(T)$, where $T$ is the truth table of $f$ on $\ell$ bits, has length
$2^{A(\ell+1)}$, and if every well-formed mod-free circuit computing $f$ on $\ell$ bits has
$|C|^c \ge 2^\ell$, then every well-formed mod-free circuit $C$ on $A(\ell + 1)$ inputs with
$|C| \le 2^{\lfloor \ell / A \rfloor}$ agrees with the function read from $\mathrm{amp}(T)$ on at
most $(1/2 + 2^{-\lfloor \ell/A \rfloor}) 2^{A(\ell+1)}$ inputs. -/
public theorem hardness_amplification (c : ℕ) (hc : 0 < c) :
    ∃ (A ℓ₀ : ℕ) (amp : List Bool → List Bool), 0 < A ∧ IsPolyTime amp ∧
      ∀ ℓ, ℓ₀ ≤ ℓ → ∀ f : List Bool → Bool,
        (amp (truthTable f ℓ)).length = 2 ^ (A * (ℓ + 1)) ∧
        ((∀ C : List (ACGate ℓ), IsCircuit C → Computes C (fun a => f (List.ofFn a)) →
            2 ^ ℓ ≤ C.length ^ c) →
          ∀ C : List (ACGate (A * (ℓ + 1))), IsCircuit C → C.length ≤ 2 ^ (ℓ / A) →
            (agreeCount C (ofTable (A * (ℓ + 1)) (amp (truthTable f ℓ))) : ℚ) ≤
              (1 / 2 + 1 / 2 ^ (ℓ / A)) * 2 ^ (A * (ℓ + 1))) := by
  obtain ⟨ℓ₀, hgood⟩ := goodParams_eventually c hc
  refine ⟨pA c, ℓ₀, ampFun c, by unfold pA pM; omega, isPolyTime_ampFun c,
    fun ℓ hℓ f => ⟨length_ampFun_truthTable c ℓ f, ?_⟩⟩
  intro hhard C hC hsize
  have G := hgood ℓ hℓ
  have : Fact (pP c ℓ).Prime := ⟨G.prime⟩
  set f₀ : Bits ℓ → Bool := fun x => f (List.ofFn x) with hf₀
  -- The mild-hardness function is hard for circuits of size `pS1 c ℓ`.
  have hard₁ : ∀ C₁ : List (ACGate (pM c * pK c ℓ + pKappa c ℓ)), IsCircuit C₁ →
      C₁.length ≤ pS1 c ℓ →
      (agreeCount C₁ (mildFun (pP c ℓ) ℓ (pM c) (pH c ℓ) (pK c ℓ) (pKappa c ℓ) f₀) : ℚ) ≤
        (1 - pDelta1 c ℓ) * 2 ^ (pM c * pK c ℓ + pKappa c ℓ) := by
    intro C₁ hC₁ hlen
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨Cf, hCf, hcomp, hCflen⟩ := worst_to_mild ℓ (pM c) (pH c ℓ) (pK c ℓ) (pP c ℓ)
      (pKappa c ℓ) G.m_pos G.le_mh G.deg_le G.lt_p G.p_le G.K_le G.le_K f₀ C₁ hC₁ hlt
    have h1 := hhard Cf hCf hcomp
    have h2 : Cf.length ^ c ≤ wtmSize ℓ (pM c) (pH c ℓ) (pK c ℓ) (pS1 c ℓ) ^ c :=
      Nat.pow_le_pow_left (hCflen.trans (wtmSize_mono _ _ _ _ hlen)) c
    exact absurd G.size (not_lt.mpr (h1.trans h2))
  -- The design.
  have hspec := Cslib.NisanWigdersonDesign.greedyDesign_spec (ℓ := pD1 c ℓ) (n := pN1 c ℓ)
    (a := pInter c ℓ) G.n1_pos G.inter_pos G.inter_lt G.design_bound
  obtain ⟨hinj, hdes⟩ := designMap_spec c ℓ hspec.1 (hspec.2.trans G.nthRoot_eq)
  -- The amplified function is hard on average on `n₂` bits.
  have key : ∀ C' : List (ACGate (pN2 c ℓ)), IsCircuit C' → C'.length ≤ 2 ^ (ℓ / pA c) →
      (agreeCount C' (ampG c ℓ f₀) : ℚ) ≤ (1 / 2 + 1 / 2 ^ (ℓ / pA c)) * 2 ^ pN2 c ℓ := by
    intro C' hC' hs'
    have hk0 : 0 < pCopies c ℓ := by unfold pCopies; positivity
    have hx := dxor_agreement (D := pD1 c ℓ) (n := pN1 c ℓ) (κ := pKappa2 c ℓ)
      (k := pCopies c ℓ) (a := pInter c ℓ) hk0 le_rfl (designMap c ℓ) hinj hdes
      (mildFun (pP c ℓ) ℓ (pM c) (pH c ℓ) (pK c ℓ) (pKappa c ℓ) f₀) (pDelta1 c ℓ)
      G.delta_pos G.delta_le (2 ^ pU c ℓ) (pS1 c ℓ) (pGrid c ℓ) G.grid_delta le_rfl
      (fun C₁ h1 h2 => hard₁ C₁ h1 h2) C' hC' hs'
    have hadv := G.advantage
    have hpos : (0 : ℚ) < 2 ^ pN2 c ℓ := by positivity
    calc (agreeCount C' (ampG c ℓ f₀) : ℚ)
        ≤ (1 / 2 + ((pCopies c ℓ : ℚ) / pGrid c ℓ +
            12 / (pCopies c ℓ * pDelta1 c ℓ ^ 2)) / 2) * 2 ^ pN2 c ℓ := hx
      _ ≤ (1 / 2 + 1 / 2 ^ (ℓ / pA c)) * 2 ^ pN2 c ℓ := by
          apply mul_le_mul_of_nonneg_right _ hpos.le
          have : (2 : ℚ) / 2 ^ pU c ℓ / 2 = 1 / 2 ^ (ℓ / pA c) := by
            unfold pU; ring
          linarith
  have heq : ofTable (pA c * (ℓ + 1)) (ampFun c (truthTable f ℓ)) =
      fun a => ampG c ℓ f₀ (fun q => a (Fin.castLE G.n2_le q)) :=
    funext (ofTable_ampFun_truthTable c ℓ f G.n2_le)
  rw [heq]
  exact agreeCount_prefix_le G.n2_le (ampG c ℓ f₀) _ _ key C hC hsize

end Cslib.Complexity.NisanWigderson
