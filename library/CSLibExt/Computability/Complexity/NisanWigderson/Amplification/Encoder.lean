/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.NisanWigderson.Amplification.CircuitKit
public import CSLibExt.Computability.Complexity.NisanWigderson.Amplification.LowDegree
public import CSLibExt.Computability.Complexity.NisanWigderson.Amplification.DerandomizedXOR
public import CSLibExt.Computability.Complexity.NisanWigderson.Amplification.Params
public import CSLibExt.Computability.Complexity.NisanWigdersonDesign
public import CSLibExt.Computability.Complexity.NisanWigderson.Bits

/-!
# The hardness-amplifying encoder

The amplified function of a truth table $t$ of length $2^\ell$: read $t$ as a function $f$ on
$\ell$ bits, take its mild-hardness function (one bit of its low-degree extension), and output the
truth table on $A(\ell + 1)$ bits of the derandomized XOR of that function over the greedy design,
the extra input bits being ignored. This file defines the encoder, reads its output back as a
function, and shows that ignoring input bits does not help a circuit: restricting the ignored
inputs to their best constants keeps the size and the admissibility.

## References

* [S. Vadhan, *Pseudorandomness* (§7.5.2, Lemma 7.48; §8.2.3, p. 298)][vadhan2012pseudorandomness]
-/

@[expose] public section

namespace Cslib.Complexity.NisanWigderson.Amplification

open Cslib.Complexity.Classes Cslib.NisanWigdersonDesign

set_option autoImplicit false

/-- **The design.** The greedy $(D_1, n_1, a)$-design. -/
def designList (c ℓ : ℕ) : List (Finset (Fin (pD1 c ℓ))) :=
  greedyDesign (pD1 c ℓ) (pN1 c ℓ) (pInter c ℓ)

/-- **Design positions.** Position $q$ of block $j$: the $q$-th smallest element of block $j$ of
the design, or $0$ when there is no such element. -/
def designMap (c ℓ : ℕ) (j : Fin (pCopies c ℓ)) (q : Fin (pN1 c ℓ)) : Fin (pD1 c ℓ) :=
  (((designList c ℓ).getD j ∅).sort (· ≤ ·)).getD q ⟨0, by unfold pD1; exact Nat.succ_pos _⟩

/-- **The amplified function.** The derandomized XOR, over the design, of the mild-hardness
function of $f$. -/
def ampG (c ℓ : ℕ) (f : Bits ℓ → Bool) : Bits (pN2 c ℓ) → Bool :=
  dxorFun (designMap c ℓ) (mildFun (pP c ℓ) ℓ (pM c) (pH c ℓ) (pK c ℓ) (pKappa c ℓ) f)

/-- **The encoder.** For a list $t$ with $\ell = \lfloor \log_2 |t| \rfloor$, the list of the
$2^{A(\ell+1)}$ values of the amplified function of $x \mapsto t_{\mathrm{num}(x)}$ on the low
$n_2$ binary digits of $i < 2^{A(\ell+1)}$, least significant first. -/
def ampFun (c : ℕ) (t : List Bool) : List Bool :=
  List.ofFn fun i : Fin (2 ^ (pA c * (Nat.log 2 t.length + 1))) =>
    ampG c (Nat.log 2 t.length) (fun x => t.getD (bitsToNat (List.ofFn x)) false)
      (fun q => (i : ℕ).testBit q)

/-! ### Binary digits -/

private lemma ampFun_eq_ofFn (c ℓ : ℕ) (t : List Bool) (ht : t.length = 2 ^ ℓ) :
    ampFun c t = List.ofFn fun i : Fin (2 ^ (pA c * (ℓ + 1))) =>
      ampG c ℓ (fun x => t.getD (bitsToNat (List.ofFn x)) false) (fun q => (i : ℕ).testBit q) := by
  have h : Nat.log 2 t.length = ℓ := by rw [ht, Nat.log_pow (by norm_num)]
  subst h
  rfl

/-- **Length of the encoded table.** The encoder applied to the truth table of $f$ on $\ell$ bits
has length $2^{A(\ell + 1)}$. -/
theorem length_ampFun_truthTable (c ℓ : ℕ) (f : List Bool → Bool) :
    (ampFun c (truthTable f ℓ)).length = 2 ^ (pA c * (ℓ + 1)) := by
  rw [ampFun_eq_ofFn c ℓ _ (by simp [truthTable]), List.length_ofFn]

/-- **Reading the encoded table.** If $n_2 \le A(\ell + 1)$, the function read from the encoder
applied to the truth table of $f$ on $\ell$ bits is the amplified function of $f$ on the first $n_2$
inputs. -/
theorem ofTable_ampFun_truthTable (c ℓ : ℕ) (f : List Bool → Bool)
    (h : pN2 c ℓ ≤ pA c * (ℓ + 1)) (a : Bits (pA c * (ℓ + 1))) :
    ofTable (pA c * (ℓ + 1)) (ampFun c (truthTable f ℓ)) a =
      ampG c ℓ (fun x => f (List.ofFn x)) (fun q => a (Fin.castLE h q)) := by
  rw [ampFun_eq_ofFn c ℓ _ (by simp [truthTable])]
  have hlt : bitsToNat (List.ofFn a) < 2 ^ (pA c * (ℓ + 1)) := by
    simpa using bitsToNat_lt (List.ofFn a)
  unfold ofTable
  rw [List.getD_eq_getElem _ _ (by simpa using hlt), List.getElem_ofFn]
  congr 1
  · funext x; exact ofTable_truthTable f x
  · funext q
    rw [show (q : ℕ) = (Fin.castLE h q : ℕ) from rfl, testBit_bitsToNat_ofFn]

/-- **Ignored inputs do not help.** If every admissible circuit of at most $s$ gates on $n$ inputs
agrees with $G$ on at most $B 2^n$ inputs, then every admissible circuit of at most $s$ gates on
$N \ge n$ inputs agrees with $G$ applied to its first $n$ inputs on at most $B 2^N$ inputs. -/
theorem agreeCount_prefix_le {n N : ℕ} (h : n ≤ N) (G : Bits n → Bool) (s : ℕ) (B : ℚ)
    (hb : ∀ C : List (ACGate n), IsCircuit C → C.length ≤ s → (agreeCount C G : ℚ) ≤ B * 2 ^ n)
    (C : List (ACGate N)) (hC : IsCircuit C) (hs : C.length ≤ s) :
    (agreeCount C (fun a => G (fun q => a (Fin.castLE h q))) : ℚ) ≤ B * 2 ^ N := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, N = n + m := ⟨N - n, by omega⟩
  let e : Bits n × Bits m ≃ Bits (n + m) :=
    { toFun := fun w q => Fin.addCases w.1 w.2 q
      invFun := fun a => (fun q => a (Fin.castAdd m q), fun q => a (Fin.natAdd n q))
      left_inv := fun w => by simp
      right_inv := fun a => by
        funext q
        refine Fin.addCases (fun q₁ => ?_) (fun q₂ => ?_) q <;> simp }
  let r (π : Bits m) (i : Fin (n + m)) : Bool ⊕ Fin n :=
    Fin.addCases (fun q₁ => .inr q₁) (fun q₂ => .inl (π q₂)) i
  have hr : ∀ π x, (fun i => (r π i).elim id x) = e (x, π) := by
    intro π x; funext i
    refine Fin.addCases (fun q₁ => ?_) (fun q₂ => ?_) i <;> simp [r, e]
  have hpre : ∀ x π, (fun q => e (x, π) (Fin.castLE h q)) = x := by
    intro x π; funext q
    have : Fin.castLE h q = Fin.castAdd m q := Fin.ext rfl
    simp [e, this]
  have hcount : agreeCount C (fun a => G (fun q => a (Fin.castLE h q))) =
      ∑ π : Bits m, agreeCount (restrict C (r π)) G := by
    unfold agreeCount
    rw [Finset.card_filter, ← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [circuitEval_restrict, hr]
    simp only [hpre]
  rw [hcount]
  push_cast
  calc ∑ π : Bits m, (agreeCount (restrict C (r π)) G : ℚ)
      ≤ ∑ _π : Bits m, B * 2 ^ n := Finset.sum_le_sum fun π _ =>
        hb _ (isCircuit_restrict hC _) (by rw [length_restrict]; exact hs)
    _ = B * 2 ^ (n + m) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp [pow_add]
        ring

/-- **The design maps are injective with small overlaps.** -/
theorem designMap_spec (c ℓ : ℕ)
    (hd : IsDesign (pD1 c ℓ) (pN1 c ℓ) (pInter c ℓ) (designList c ℓ))
    (hlen : (designList c ℓ).length = pCopies c ℓ) :
    (∀ j, Function.Injective (designMap c ℓ j)) ∧
      ∀ j j', j ≠ j' →
        (Finset.univ.filter fun q => ∃ q', designMap c ℓ j' q' = designMap c ℓ j q).card ≤
          pInter c ℓ := by
  classical
  -- block `j` of the design and its sorted list
  have hblock : ∀ j : Fin (pCopies c ℓ), (designList c ℓ).getD j ∅ =
      (designList c ℓ).get ⟨j, by rw [hlen]; exact j.isLt⟩ := by
    intro j; rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact j.isLt)]; rfl
  have hcard : ∀ j : Fin (pCopies c ℓ), ((designList c ℓ).getD j ∅).card = pN1 c ℓ := by
    intro j; rw [hblock]; exact hd.1 _
  have hsortlen : ∀ j : Fin (pCopies c ℓ),
      (((designList c ℓ).getD j ∅).sort (· ≤ ·)).length = pN1 c ℓ := by
    intro j; rw [Finset.length_sort, hcard]
  have hmap : ∀ j q, designMap c ℓ j q =
      (((designList c ℓ).getD j ∅).sort (· ≤ ·))[q.val]'(by rw [hsortlen]; exact q.isLt) := by
    intro j q
    unfold designMap
    rw [List.getD_eq_getElem _ _ (by rw [hsortlen]; exact q.isLt)]
  have hmem : ∀ (j : Fin (pCopies c ℓ)) (q : Fin (pN1 c ℓ)),
      designMap c ℓ j q ∈ (designList c ℓ).getD j ∅ := by
    intro j q; rw [hmap, ← Finset.mem_sort (· ≤ ·)]; exact List.getElem_mem _
  have hinj : ∀ j, Function.Injective (designMap c ℓ j) := by
    intro j q q' hqq
    rw [hmap, hmap] at hqq
    exact Fin.ext ((Finset.sort_nodup _ _).getElem_inj_iff.mp hqq)
  refine ⟨hinj, fun j j' hjj => ?_⟩
  have hsub : (Finset.univ.filter fun q => ∃ q', designMap c ℓ j' q' = designMap c ℓ j q).card ≤
      ((designList c ℓ).getD j ∅ ∩ (designList c ℓ).getD j' ∅).card := by
    refine Finset.card_le_card_of_injOn (designMap c ℓ j) (fun q hq => ?_)
      (fun q _ q' _ h => hinj j h)
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hq
    obtain ⟨q', hq'⟩ := hq
    simp only [Finset.coe_inter, Set.mem_inter_iff, Finset.mem_coe]
    exact ⟨hmem j q, hq' ▸ hmem j' q'⟩
  refine hsub.trans ?_
  rw [hblock, hblock]
  exact hd.2 _ _ (fun h => hjj (Fin.ext (by simpa using congrArg Fin.val h)))

end Cslib.Complexity.NisanWigderson.Amplification
