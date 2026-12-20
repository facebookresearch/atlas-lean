/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.NisanWigderson.Bits
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The seed list as the outputs of the Nisan–Wigderson generator

The seed list of the derandomized algorithm lists, for every seed $z < 2^d$, the output of the
Nisan–Wigderson generator on the binary digits of $z$, built from the blocks of the greedy
design. We identify the seeds $z < 2^d$ with the assignments $\{0,1\}^d$ through their binary
digits, so that the number of entries of the seed list accepted by a test equals the acceptance
count of a circuit computing the test under the generator. The majority vote over the seed list
then decides every problem in BPP for which the generator fools the circuits of the verifier.

## References

* [S. Vadhan, *Pseudorandomness* (§7.1.2, Theorem 7.5; §7.4.2, Theorem 7.19 and
  Construction 7.23)][vadhan2012pseudorandomness]
-/

public section

namespace Cslib.Complexity.NisanWigderson.Assembly

open Cslib.Complexity.Classes Cslib.NisanWigdersonDesign

set_option autoImplicit false

/-- **Counting seeds by their digits.** Let $F$ map numbers to lists and $G$ map assignments of
$d$ bits to lists, with $F(z) = G(z_0, \dots, z_{d-1})$ for the binary digits $z_k$ of $z$. For a
test $P$, the number of entries of the list $F(0), \dots, F(2^d - 1)$ that pass $P$ equals the
number of assignments $w \in \{0,1\}^d$ with $P(G(w))$ true. -/
theorem length_filter_map_range {d : ℕ} (F : ℕ → List Bool) (G : (Fin d → Bool) → List Bool)
    (hFG : ∀ z, F z = G fun k => z.testBit k.val) (P : List Bool → Bool) :
    (((List.range (2 ^ d)).map F).filter P).length =
      (Finset.univ.filter fun w : Fin d → Bool => P (G w) = true).card := by
  rw [List.filter_map, List.length_map]
  have hnd : ((List.range (2 ^ d)).filter (P ∘ F)).Nodup := List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnd, List.toFinset_filter, List.toFinset_range]
  have hinv : ∀ w : Fin d → Bool,
      (fun k : Fin d => (bitsToNat (List.ofFn w)).testBit k.val) = w := by
    intro w
    funext k
    rw [testBit_bitsToNat]
    simp
  refine Finset.card_nbij' (fun z k => z.testBit k.val) (fun w => bitsToNat (List.ofFn w))
    ?_ ?_ ?_ ?_
  · intro z hz
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq, Finset.mem_univ,
      true_and, Function.comp_apply] at hz ⊢
    rw [← hFG]
    exact hz.2
  · intro w hw
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq, Finset.mem_univ,
      true_and, Function.comp_apply] at hw ⊢
    refine ⟨by simpa using bitsToNat_lt (List.ofFn w), ?_⟩
    rw [hFG, hinv]
    exact hw
  · intro z hz
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hz
    apply Nat.eq_of_testBit_eq
    intro i
    rw [testBit_bitsToNat]
    by_cases hi : i < d
    · simp [hi]
    · rw [Nat.testBit_lt_two_pow
        (lt_of_lt_of_le hz.1 (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hi)))]
      simp [hi]
  · intro w _
    exact hinv w

/-- **Index maps of a design.** Let $B$ be an $(d, \ell, a)$-design, given as a list of blocks,
with at least $m$ blocks. Listing each of the first $m$ blocks in increasing order gives index
maps $S_0, \dots, S_{m-1}$ from $\{0, \dots, \ell - 1\}$ to $\{0, \dots, d - 1\}$ that are
injective, with images meeting pairwise in at most $a$ points, such that for every table $t$ and
seed $z$ the entry of $z$ built from the first $m$ blocks, as in the seed list, is the output of
the Nisan–Wigderson generator for $S$ and the function read from $t$, on the binary digits
of $z$. -/
theorem exists_blockMaps {d ℓ a m : ℕ} (B : List (Finset (Fin d)))
    (hB : IsDesign d ℓ a B) (hm : m ≤ B.length) :
    ∃ S : Fin m → Fin ℓ → Fin d, (∀ i, Function.Injective (S i)) ∧
      (∀ i j, i ≠ j → (Finset.univ.image (S i) ∩ Finset.univ.image (S j)).card ≤ a) ∧
      ∀ (t : List Bool) (z : ℕ),
        (B.take m).map (fun T => t.getD (bitsToNat ((T.sort (· ≤ ·)).map
          fun k : Fin d => z.testBit k.val)) false) =
          List.ofFn (nwGen S (ofTable ℓ t) fun k => z.testBit k.val) := by
  let T : Fin m → Finset (Fin d) := fun i => B.get ⟨i, lt_of_lt_of_le i.2 hm⟩
  have hT : ∀ i, (T i).card = ℓ := fun i => hB.1 _
  have hlen : ∀ i, ((T i).sort (· ≤ ·)).length = ℓ := fun i => by
    rw [Finset.length_sort, hT]
  let S : Fin m → Fin ℓ → Fin d := fun i j =>
    ((T i).sort (· ≤ ·)).get ⟨j, by rw [hlen]; exact j.2⟩
  have himage : ∀ i, Finset.univ.image (S i) = T i := by
    intro i
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩
      exact (Finset.mem_sort (· ≤ ·)).mp (List.get_mem _ _)
    · intro hy
      obtain ⟨k, hk⟩ := List.get_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hy)
      exact ⟨⟨k, by rw [← hlen i]; exact k.2⟩, hk⟩
  have hrow : ∀ (z : ℕ) (i : Fin m),
      List.ofFn ((fun k : Fin d => z.testBit k.val) ∘ S i) =
        ((T i).sort (· ≤ ·)).map fun k : Fin d => z.testBit k.val := by
    intro z i
    apply List.ext_getElem
    · simp [hlen]
    · intro k _ _
      simp [S]
  refine ⟨S, fun i j₁ j₂ h => ?_, fun i j hij => ?_, fun t z => ?_⟩
  · have := (List.Nodup.get_inj_iff (Finset.sort_nodup (T i) (· ≤ ·))).mp h
    exact Fin.ext (by simpa using congrArg Fin.val this)
  · rw [himage, himage]
    exact hB.2 _ _ fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))
  · have hL : (B.take m).map (fun T => t.getD (bitsToNat ((T.sort (· ≤ ·)).map
          fun k : Fin d => z.testBit k.val)) false) =
        List.ofFn fun i : Fin m => t.getD (bitsToNat (((T i).sort (· ≤ ·)).map
          fun k : Fin d => z.testBit k.val)) false := by
      apply List.ext_getElem
      · simp [hm]
      · intro i _ _
        simp [T]
    rw [hL]
    congr 1
    funext i
    simp only [nwGen, ofTable]
    rw [hrow z i]

/-- **Acceptance counts of a circuit computing a test.** If a circuit $C$ on $m$ inputs computes
$h$, then for every map $G$ from $\{0,1\}^d$ to $\{0,1\}^m$, the acceptance count of $C$ under $G$
is the number of $z \in \{0,1\}^d$ with $h(G(z))$ true. -/
theorem acceptCount_eq_card {d m : ℕ} {h : (Fin m → Bool) → Bool} {C : List (ACGate m)}
    (hC : Computes C h) (G : (Fin d → Bool) → Fin m → Bool) :
    acceptCount C G = (Finset.univ.filter fun z : Fin d → Bool => h (G z) = true).card := by
  simp [acceptCount, hC _]

/-- **The majority vote with no random bits.** If the polynomial $p$ vanishes at $n = |x|$ and a
bit $b$ satisfies the BPP acceptance condition for the verifier $R$ at $x$ with $p(n) = 0$ random
bits, then $b$ is the majority vote of $R(x, \cdot)$ over the seed list. -/
theorem seedList_majority_zero {α D : ℕ} {p : Polynomial ℕ} {x t : List Bool}
    {R : List Bool × List Bool → Bool} {b : Bool} (hm : p.eval x.length = 0)
    (hBPP : (b = true →
        3 * Set.ncard {r : Fin (p.eval x.length) → Bool | R (x, List.ofFn r) = true} ≥
          2 * 2 ^ (p.eval x.length)) ∧
      (b = false →
        3 * Set.ncard {r : Fin (p.eval x.length) → Bool | R (x, List.ofFn r) = true} ≤
          2 ^ (p.eval x.length))) :
    b = decide ((seedList α D p x t).length ≤
      2 * ((seedList α D p x t).filter fun y => R (x, y)).length) := by
  have hb : b = R (x, []) := by
    revert hBPP
    generalize p.eval x.length = m at hm ⊢
    subst hm
    have hset : {r : Fin 0 → Bool | R (x, List.ofFn r) = true} =
        if R (x, []) = true then Set.univ else ∅ := by
      ext r
      split_ifs with h <;> simp [h]
    rw [hset]
    cases b <;> cases hR : R (x, []) <;> simp [Set.ncard_univ]
  have hall : ∀ y ∈ seedList α D p x t, y = [] := by
    unfold seedList
    simp only [hm, List.take_zero, List.map_nil, List.mem_map]
    rintro y ⟨z, -, rfl⟩
    rfl
  have hpos : 0 < (seedList α D p x t).length := by
    unfold seedList
    simp only [List.length_map, List.length_range]
    positivity
  have hfil : (seedList α D p x t).filter (fun y => R (x, y)) =
      (seedList α D p x t).filter (fun _ => R (x, [])) :=
    List.filter_congr fun y hy => by rw [hall y hy]
  rw [hfil, hb]
  cases hR : R (x, [])
  · rw [List.filter_false, List.length_nil, Nat.mul_zero]
    exact (decide_eq_false (by omega)).symm
  · rw [List.filter_true]
    exact (decide_eq_true (by omega)).symm

/-- **The majority vote over the seed list decides BPP.** Let $x$ be an input of length $n$ with
$m = p(n) > 0$, $L = \lfloor \log_2 n \rfloor + 1$, $a = \alpha L$, and let $t$ be a table of
length $2^\ell$ with $0 < a < \ell$ and $10 \ell^2 < a \cdot DL$, where $m^{10} \le 2^a$. Assume
the Nisan–Wigderson reconstruction bound (with constant $c_0$) and the greedy design guarantee,
and that no circuit on $\ell$ inputs of size at most $s + c_0 m (2^a + 1)$ agrees with the
function read from $t$ on more than a $1/2 + 1/(7m)$ fraction of inputs. If a circuit of size at
most $s$ computes $R(x, \cdot)$ on $m$ bits and $b$ satisfies the BPP acceptance condition for
$R$ at $x$, then $b$ is the majority vote of $R(x, \cdot)$ over the seed list. -/
theorem seedList_majority {α D : ℕ} {p : Polynomial ℕ} {x t : List Bool} {ℓ s c₀ : ℕ}
    {R : List Bool × List Bool → Bool} {b : Bool}
    (hW4 : ∀ (ℓ d m a s : ℕ) (S : Fin m → Fin ℓ → Fin d),
      0 < m → (∀ i, Function.Injective (S i)) →
      (∀ i j, i ≠ j → (Finset.univ.image (S i) ∩ Finset.univ.image (S j)).card ≤ a) →
      ∀ (g : (Fin ℓ → Bool) → Bool) (ε : ℚ),
        (∀ C : List (ACGate ℓ), IsCircuit C → C.length ≤ s + c₀ * m * (2 ^ a + 1) →
          (agreeCount C g : ℚ) ≤ (1 / 2 + ε / m) * 2 ^ ℓ) →
        ∀ D : List (ACGate m), IsCircuit D → D.length ≤ s →
          |(acceptCount D (nwGen S g) : ℚ) / 2 ^ d -
            (acceptCount (d := m) D id : ℚ) / 2 ^ m| ≤ ε)
    (H8 : ∀ {ℓ n a : ℕ}, 0 < n → 0 < a → a < n → 10 * n ^ 2 < a * ℓ →
      IsDesign ℓ n a (greedyDesign ℓ n a) ∧
        (greedyDesign ℓ n a).length = Nat.nthRoot 10 (2 ^ a))
    (ht : t.length = 2 ^ ℓ) (hm : 0 < p.eval x.length)
    (ha : 0 < α * (Nat.log 2 x.length + 1)) (haℓ : α * (Nat.log 2 x.length + 1) < ℓ)
    (hD : 10 * ℓ ^ 2 < α * (Nat.log 2 x.length + 1) * (D * (Nat.log 2 x.length + 1)))
    (hroot : p.eval x.length ^ 10 ≤ 2 ^ (α * (Nat.log 2 x.length + 1)))
    (hhard : ∀ C : List (ACGate ℓ), IsCircuit C →
      C.length ≤ s + c₀ * p.eval x.length * (2 ^ (α * (Nat.log 2 x.length + 1)) + 1) →
        (agreeCount C (ofTable ℓ t) : ℚ) ≤
          (1 / 2 + 1 / 7 / ((p.eval x.length : ℕ) : ℚ)) * 2 ^ ℓ)
    (C : List (ACGate (p.eval x.length))) (hC : IsCircuit C) (hCs : C.length ≤ s)
    (hCR : Computes C fun r => R (x, List.ofFn r))
    (hBPP : (b = true →
        3 * Set.ncard {r : Fin (p.eval x.length) → Bool | R (x, List.ofFn r) = true} ≥
          2 * 2 ^ (p.eval x.length)) ∧
      (b = false →
        3 * Set.ncard {r : Fin (p.eval x.length) → Bool | R (x, List.ofFn r) = true} ≤
          2 ^ (p.eval x.length))) :
    b = decide ((seedList α D p x t).length ≤
      2 * ((seedList α D p x t).filter fun y => R (x, y)).length) := by
  have hℓ : Nat.log 2 t.length = ℓ := by rw [ht, Nat.log_pow (by norm_num)]
  subst hℓ
  set a := α * (Nat.log 2 x.length + 1) with hadef
  set ℓ := Nat.log 2 t.length with hℓdef
  set d := min (10 * ℓ ^ 2 / a + 1) (D * (Nat.log 2 x.length + 1)) with hd
  have hda : 10 * ℓ ^ 2 < a * d := by
    rcases min_cases (10 * ℓ ^ 2 / a + 1) (D * (Nat.log 2 x.length + 1)) with ⟨h, -⟩ | ⟨h, -⟩ <;>
      rw [hd, h]
    · exact Nat.lt_mul_div_succ _ ha
    · exact hD
  obtain ⟨hdes, hlen⟩ := H8 (by omega) ha haℓ hda
  have hmB : p.eval x.length ≤ (greedyDesign d ℓ a).length := by
    rw [hlen, Nat.le_nthRoot_iff (by norm_num)]
    exact hroot
  obtain ⟨S, hinj, hint, hrow⟩ := exists_blockMaps _ hdes hmB
  have hseed : seedList α D p x t = (List.range (2 ^ d)).map fun z =>
      List.ofFn (nwGen S (ofTable ℓ t) fun k => z.testBit k.val) := by
    change (List.range (2 ^ d)).map (fun z =>
      ((greedyDesign d ℓ a).take (p.eval x.length)).map fun T =>
      t.getD (bitsToNat ((T.sort (· ≤ ·)).map fun k : Fin d => z.testBit k.val)) false) = _
    congr 1
    funext z
    exact hrow t z
  have hlenS : (seedList α D p x t).length = 2 ^ d := by
    rw [hseed, List.length_map, List.length_range]
  have hcount : ((seedList α D p x t).filter fun y => R (x, y)).length =
      acceptCount C (nwGen S (ofTable ℓ t)) := by
    rw [hseed, length_filter_map_range
      (fun z => List.ofFn (nwGen S (ofTable ℓ t) fun k => z.testBit k.val))
      (fun w => List.ofFn (nwGen S (ofTable ℓ t) w)) (fun z => rfl),
      acceptCount_eq_card hCR]
  have hN : Set.ncard {r : Fin (p.eval x.length) → Bool | R (x, List.ofFn r) = true} =
      acceptCount (d := p.eval x.length) C id := by
    rw [acceptCount_eq_card hCR, ← Set.ncard_coe_finset]
    congr 1
    ext r
    simp
  have hW := hW4 ℓ d (p.eval x.length) a s S hm hinj hint (ofTable ℓ t) (1 / 7) hhard C hC hCs
  rw [← hN] at hW
  rw [hlenS, hcount]
  generalize acceptCount C (nwGen S (ofTable ℓ t)) = Ng at hW ⊢
  generalize Set.ncard {r : Fin (p.eval x.length) → Bool | R (x, List.ofFn r) = true} = N
    at hW hBPP
  generalize p.eval x.length = m at hW hBPP
  have h2d : (0 : ℚ) < 2 ^ d := by positivity
  have h2m : (0 : ℚ) < 2 ^ m := by positivity
  obtain ⟨hlo, hhi⟩ := abs_le.mp hW
  cases b
  · have hq : (3 : ℚ) * N ≤ 2 ^ m := by exact_mod_cast hBPP.2 rfl
    have h3 : (N : ℚ) / 2 ^ m ≤ 1 / 3 := by
      rw [div_le_iff₀ h2m]
      linarith
    have h4 : (Ng : ℚ) / 2 ^ d < 1 / 2 := by linarith
    rw [div_lt_iff₀ h2d] at h4
    symm
    apply decide_eq_false
    intro hle
    have : ((2 ^ d : ℕ) : ℚ) ≤ ((2 * Ng : ℕ) : ℚ) := by exact_mod_cast hle
    push_cast at this
    linarith
  · have hq : (2 : ℚ) * 2 ^ m ≤ 3 * N := by exact_mod_cast hBPP.1 rfl
    have h3 : (2 : ℚ) / 3 ≤ (N : ℚ) / 2 ^ m := by
      rw [le_div_iff₀ h2m]
      linarith
    have h4 : (1 : ℚ) / 2 < (Ng : ℚ) / 2 ^ d := by linarith
    rw [lt_div_iff₀ h2d] at h4
    symm
    apply decide_eq_true
    have : ((2 ^ d : ℕ) : ℚ) ≤ ((2 * Ng : ℕ) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast this

end Cslib.Complexity.NisanWigderson.Assembly
