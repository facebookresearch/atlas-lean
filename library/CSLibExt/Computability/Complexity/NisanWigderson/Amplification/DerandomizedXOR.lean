/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.NisanWigderson.Amplification.CircuitKit
public import CSLibExt.Computability.Complexity.NisanWigderson.Amplification.Model
public import CSLibExt.Computability.Complexity.NisanWigderson.Amplification.PairwiseHash

/-!
# A derandomized XOR lemma

From a seed $(r, t, b)$ the generator takes $k$ blocks $y_j = r|_{S_j} \oplus w_j(t, b)$, where
$S_0, \dots, S_{k-1}$ are blocks of a combinatorial design with pairwise intersections of at most
$a$ positions and $w$ is the Hankel hash, and outputs $f(y_0) \oplus \cdots \oplus f(y_{k-1})$.
`dxor_agreement`: let $0 < k \le 2^\kappa$, $0 < \delta \le 1$ and $M \delta \ge 2$, and let $s_1$
be at least an explicit bound in $M$, $s$ and the other parameters. If every well-formed mod-free
circuit with at most $s_1$ gates agrees with $f$ on at most a $1 - \delta$ fraction of its inputs,
then every well-formed mod-free circuit with at most $s$ gates agrees with the generator's output
on at most a $1/2 + (k/M + 12/(k\delta^2))/2$ fraction of the seeds.

Vadhan's survey (§8.2.3, p. 298) credits derandomized versions of the XOR lemma to Impagliazzo and
Wigderson, and (pp. 300–301) cites Trevisan, Tulsiani and Vadhan for the relation between
Impagliazzo's Hardcore Theorem and regularity lemmas. This generator and its analysis are derived
here, from the hybrid argument of the Nisan–Wigderson generator and pairwise independence.

## References

* [S. Vadhan, *Pseudorandomness* (§3.5, Proposition 3.28; §3.6, Problem 3.3; §7.4.2,
  Construction 7.23 and Theorem 7.24; §8.2.3, pp. 298 and 300–301)][vadhan2012pseudorandomness]
* [S. Arora and B. Barak, *Computational Complexity: A Modern Approach* (§17.2, Theorem 17.2
  and Lemma 17.5)][arora2007complexity]
-/

@[expose] public section

namespace Cslib.Complexity.NisanWigderson.Amplification

open Cslib.Complexity.Classes Cslib.Complexity.HardcoreModel Finset

set_option autoImplicit false

/-- **Design part of a seed.** The first $D$ bits of a seed of $D + ((n + \kappa) + n)$ bits. -/
def seedDesign {D n κ : ℕ} (r : Bits (D + ((n + κ) + n))) : Bits D :=
  fun q => r (Fin.castAdd _ q)

/-- **Hash key of a seed.** The next $n + \kappa$ bits of a seed. -/
def seedKey {D n κ : ℕ} (r : Bits (D + ((n + κ) + n))) : Bits (n + κ) :=
  fun q => r (Fin.natAdd D (Fin.castAdd n q))

/-- **Hash shift of a seed.** The last $n$ bits of a seed. -/
def seedShift {D n κ : ℕ} (r : Bits (D + ((n + κ) + n))) : Bits n :=
  fun q => r (Fin.natAdd D (Fin.natAdd (n + κ) q))

/-- **Block of the derandomized XOR.** Block $j$ of a seed: the design bits at the positions
$S_j(0), \dots, S_j(n-1)$, XOR the Hankel hash of $j$ under the seed's key and shift. -/
def dxorBlock {D n κ k : ℕ} (S : Fin k → Fin n → Fin D) (r : Bits (D + ((n + κ) + n)))
    (j : Fin k) : Bits n :=
  fun q => xor (seedDesign r (S j q)) (hankel n κ j (seedKey r) (seedShift r) q)

/-- **The derandomized XOR.** The parity of the number of blocks $j$ of the seed with
$f(y_j)$ true. -/
def dxorFun {D n κ k : ℕ} (S : Fin k → Fin n → Fin D) (f : Bits n → Bool)
    (r : Bits (D + ((n + κ) + n))) : Bool :=
  decide ((univ.filter fun j => f (dxorBlock S r j)).card % 2 = 1)

/-! ### Signs and agreement -/

/-- Correlation of two Boolean functions as twice the agreement minus the size. -/
private lemma sum_sgn_mul {α : Type*} [Fintype α] (a b : α → Bool) :
    ∑ x, bitSign (a x) * bitSign (b x) =
      2 * ((univ.filter fun x => b x = a x).card : ℚ) - Fintype.card α := by
  classical
  have h1 : ∀ x, bitSign (a x) * bitSign (b x) = 2 * (if b x = a x then (1 : ℚ) else 0) - 1 := by
    intro x; cases a x <;> cases b x <;> norm_num [bitSign]
  simp only [h1, sum_sub_distrib, ← mul_sum, sum_boole, sum_const, card_univ, nsmul_eq_mul,
    mul_one]

private lemma agreeCount_eq_of_computes {m : ℕ} {C : List (ACGate m)} {h : Bits m → Bool}
    (hc : Computes C h) (g : Bits m → Bool) :
    agreeCount C g = (univ.filter fun r => h r = g r).card := by
  unfold agreeCount
  congr 1
  ext r
  simp [hc r]

private lemma sgn_foldr {ι : Type*} (L : List ι) (b : ι → Bool) (c : Bool) :
    bitSign (L.foldr (fun j acc => xor (b j) acc) c) =
      (L.map fun j => bitSign (b j)).prod * bitSign c := by
  induction L with
  | nil => simp
  | cons j L ih => simp [bitSign_xor, ih, mul_assoc]

private lemma sgn_dxorFun {D n κ k : ℕ} (S : Fin k → Fin n → Fin D) (f : Bits n → Bool)
    (r : Bits (D + ((n + κ) + n))) :
    bitSign (dxorFun S f r) = ∏ j, bitSign (f (dxorBlock S r j)) :=
  bitSign_parity (fun j => f (dxorBlock S r j))

/-! ### Translating a seed along one block -/

/-- The bits `z` placed at the positions `S` of the design part of a seed, zero elsewhere. -/
private def seedIns {D n κ : ℕ} (S : Fin n → Fin D) (z : Bits n) : Bits (D + ((n + κ) + n)) :=
  fun q => if h : q.val < D then decide (∃ p, S p = ⟨q.val, h⟩ ∧ z p = true) else false

private def xorBits {N : ℕ} (a b : Bits N) : Bits N := fun q => xor (a q) (b q)

private lemma seedDesign_xor_seedIns {D n κ : ℕ} (S : Fin n → Fin D) (r : Bits (D + ((n + κ) + n)))
    (z : Bits n) (q : Fin D) :
    seedDesign (xorBits r (seedIns (κ := κ) S z)) q =
      xor (seedDesign r q) (decide (∃ p, S p = q ∧ z p = true)) := by
  simp [seedDesign, xorBits, seedIns, Fin.castAdd]

private lemma seedKey_xor_seedIns {D n κ : ℕ} (S : Fin n → Fin D) (r : Bits (D + ((n + κ) + n)))
    (z : Bits n) : seedKey (xorBits r (seedIns (κ := κ) S z)) = seedKey r := by
  funext q
  simp [seedKey, xorBits, seedIns, Fin.natAdd]

private lemma seedShift_xor_seedIns {D n κ : ℕ} (S : Fin n → Fin D)
    (r : Bits (D + ((n + κ) + n))) (z : Bits n) :
    seedShift (xorBits r (seedIns (κ := κ) S z)) = seedShift r := by
  funext q
  simp [seedShift, xorBits, seedIns, Fin.natAdd]

private lemma dxorBlock_translate {D n κ k : ℕ} (S : Fin k → Fin n → Fin D) (i j : Fin k)
    (r : Bits (D + ((n + κ) + n))) (z : Bits n) (p : Fin n) :
    dxorBlock S (xorBits r (seedIns (κ := κ) (S i) z)) j p =
      xor (dxorBlock S r j p) (decide (∃ p', S i p' = S j p ∧ z p' = true)) := by
  simp only [dxorBlock, seedDesign_xor_seedIns, seedKey_xor_seedIns, seedShift_xor_seedIns]
  cases seedDesign r (S j p) <;> cases hankel n κ j (seedKey r) (seedShift r) p <;> simp

private lemma dxorBlock_translate_self {D n κ k : ℕ} (S : Fin k → Fin n → Fin D) (i : Fin k)
    (hinj : Function.Injective (S i)) (r : Bits (D + ((n + κ) + n))) (z : Bits n) :
    dxorBlock S (xorBits r (seedIns (κ := κ) (S i) z)) i =
      fun p => xor (dxorBlock S r i p) (z p) := by
  funext p
  rw [dxorBlock_translate]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨p', hp', hz⟩
    rw [← hinj hp']; exact hz
  · intro hz; exact ⟨p, rfl, hz⟩

/-- The seed whose block `i` is `x`, obtained from `r` by changing only the design bits of
block `i`. -/
private def moveSeed {D n κ k : ℕ} (S : Fin k → Fin n → Fin D) (i : Fin k)
    (r : Bits (D + ((n + κ) + n))) (x : Bits n) : Bits (D + ((n + κ) + n)) :=
  xorBits r (seedIns (S i) (fun p => xor (x p) (dxorBlock S r i p)))

private lemma dxorBlock_moveSeed {D n κ k : ℕ} (S : Fin k → Fin n → Fin D) (i : Fin k)
    (hinj : Function.Injective (S i)) (r : Bits (D + ((n + κ) + n))) (x : Bits n) :
    dxorBlock S (moveSeed S i r x) i = x := by
  funext p
  rw [moveSeed, dxorBlock_translate_self S i hinj]
  change xor (dxorBlock S r i p) (xor (x p) (dxorBlock S r i p)) = x p
  cases x p <;> cases dxorBlock S r i p <;> rfl

private lemma xorBits_involutive {N : ℕ} (v : Bits N) :
    Function.Involutive (fun r : Bits N => xorBits r v) := by
  intro r; funext q; simp [xorBits]

/-- Averaging over seeds equals averaging over seeds and the value of block `i`. -/
private lemma sum_moveSeed {D n κ k : ℕ} (S : Fin k → Fin n → Fin D) (i : Fin k)
    (φ : Bits (D + ((n + κ) + n)) → ℚ) :
    ∑ r, ∑ x, φ (moveSeed S i r x) = 2 ^ n * ∑ r, φ r := by
  have step1 : ∀ r, ∑ x, φ (moveSeed S i r x)
      = ∑ z, φ (xorBits r (seedIns (κ := κ) (S i) z)) := by
    intro r
    have hinv : Function.Involutive (fun x : Bits n => fun p => xor (x p) (dxorBlock S r i p)) := by
      intro x; funext p; simp
    exact Equiv.sum_comp (hinv.toPerm _) (fun z => φ (xorBits r (seedIns (S i) z)))
  simp only [step1]
  rw [Finset.sum_comm]
  have step2 : ∀ z : Bits n, ∑ r, φ (xorBits r (seedIns (κ := κ) (S i) z)) = ∑ r, φ r :=
    fun z => Equiv.sum_comp ((xorBits_involutive _).toPerm _) φ
  simp only [step2, sum_const, card_univ, Fintype.card_pi, Fintype.card_bool, prod_const,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-! ### The test circuits of the hybrid argument -/

private lemma moveSeed_apply {D n κ k : ℕ} (S : Fin k → Fin n → Fin D) (i : Fin k)
    (r : Bits (D + ((n + κ) + n))) (x : Bits n) (q : Fin (D + ((n + κ) + n))) :
    moveSeed S i r x q = xor (r q) (if h : q.val < D then
      decide (∃ p, S i p = ⟨q.val, h⟩ ∧ xor (x p) (dxorBlock S r i p) = true) else false) := rfl

/-- Each bit of the moved seed is an input bit, a negated input bit or a constant. -/
private lemma hasWire_moveSeed {D n κ k : ℕ} (S : Fin k → Fin n → Fin D) (i : Fin k)
    (hinj : Function.Injective (S i)) (r : Bits (D + ((n + κ) + n)))
    {Q : List (ACGate n)} (hvar : ∀ p, HasWire Q (fun x => x p))
    (hnot : ∀ p, HasWire Q (fun x => !(x p))) (hc : ∀ b, HasWire Q (fun _ => b))
    (q : Fin (D + ((n + κ) + n))) : HasWire Q (fun x => moveSeed S i r x q) :=
        by
  by_cases h : ∃ p, (S i p).val = q.val
  · obtain ⟨p, hp⟩ := h
    have hq : q.val < D := hp ▸ (S i p).isLt
    have key : ∀ x : Bits n, moveSeed S i r x q =
        xor (x p) (xor (r q) (dxorBlock S r i p)) := by
      intro x
      rw [moveSeed_apply, dite_eq_left hq]
      have hd : decide (∃ p', S i p' = ⟨q.val, hq⟩ ∧ xor (x p') (dxorBlock S r i p') = true) =
          xor (x p) (dxorBlock S r i p) := by
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        constructor
        · rintro ⟨p', hp', hx⟩
          have : S i p' = S i p := Fin.ext (by rw [hp']; exact hp.symm)
          rw [← hinj this]; exact hx
        · intro hx; exact ⟨p, Fin.ext hp, hx⟩
      rw [hd]
      cases x p <;> cases r q <;> cases dxorBlock S r i p <;> rfl
    by_cases hc' : xor (r q) (dxorBlock S r i p) = true
    · have : (fun x : Bits n => moveSeed S i r x q) = fun x => !(x p) := by
        funext x; rw [key, hc']; cases x p <;> rfl
      rw [this]; exact hnot p
    · have : (fun x : Bits n => moveSeed S i r x q) = fun x => x p := by
        funext x; rw [key]; simp only [Bool.not_eq_true] at hc'; rw [hc']; cases x p <;> rfl
      rw [this]; exact hvar p
  · push Not at h
    have : (fun x : Bits n => moveSeed S i r x q) = fun _ => r q := by
      funext x
      rw [moveSeed_apply]
      split_ifs with hq
      · have hd : decide (∃ p', S i p' = ⟨q.val, hq⟩ ∧
            xor (x p') (dxorBlock S r i p') = true) = false := by
          simp only [decide_eq_false_iff_not, not_exists, not_and]
          intro p' hp'
          exact absurd (congrArg Fin.val hp') (h p')
        rw [hd]; simp
      · simp
    rw [this]; exact hc (r q)

/-- Block `j ≠ i` of the moved seed depends only on the positions of block `i` that block `j`
shares. -/
private lemma dxorBlock_moveSeed_congr {D n κ k : ℕ} (S : Fin k → Fin n → Fin D) (i j : Fin k)
    (r : Bits (D + ((n + κ) + n))) {x x' : Bits n}
    (hxx : ∀ p, (∃ q', S j q' = S i p) → x p = x' p) :
    dxorBlock S (moveSeed S i r x) j
        = dxorBlock S (moveSeed S i r x') j := by
  funext p
  rw [moveSeed, moveSeed, dxorBlock_translate,
      dxorBlock_translate]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨p', hp', hx⟩; exact ⟨p', hp', by rw [← hxx p' ⟨p, hp'.symm⟩]; exact hx⟩
  · rintro ⟨p', hp', hx⟩; exact ⟨p', hp', by rw [hxx p' ⟨p, hp'.symm⟩]; exact hx⟩

/-- The test circuit: with block `i` as input and the rest of the seed fixed, the XOR of
Boolean functions of the other blocks and of the predictor's output. -/
private lemma exists_test {D n κ k a : ℕ} (S : Fin k → Fin n → Fin D)
    (hinj : ∀ j, Function.Injective (S j))
    (hdes : ∀ j j', j ≠ j' → (univ.filter fun q => ∃ q', S j' q' = S j q).card ≤ a)
    (i : Fin k) (r : Bits (D + ((n + κ) + n))) (β : Fin k → Bits n → Bool)
    (C : List (ACGate (D + ((n + κ) + n)))) (hC : IsCircuit C) (hne : C ≠ [])
    (P : List (ACGate n)) (hP : IsCircuit P) :
    ∃ Q, P <+: Q ∧ IsCircuit Q ∧ P.length < Q.length ∧
      Q.length ≤ P.length + (2 * n + 2 + C.length + k * lookupCost a + 5 * k) + 1 ∧
      ∀ x, output Q x = (List.finRange k).foldr
        (fun j acc => xor (if j
            = i then false else β j (dxorBlock S (moveSeed S i r x) j)) acc)
        (output C (moveSeed S i r x)) := by
  classical
  -- input wires, negated input wires and constants
  have h1 : Ext P (2 * n + 2) (fun Q => (∀ p, HasWire Q (fun x => x p)) ∧
      (∀ p, HasWire Q (fun x => !(x p))) ∧ ∀ b, HasWire Q (fun _ => b)) := by
    have hv := ext_each (P := P) (List.finRange n) 1 (g := fun p x => x p)
      (fun Q _ p _ => ext_var Q p)
    refine (hv.bind (d := n + 2) fun Q1 h1 hQ1 => ?_).weaken (by simp; omega) (fun _ _ h => h)
    have hn := ext_each (P := Q1) (List.finRange n) 1 (g := fun p x => !(x p))
      (fun Q _ p _ => ext_not ((hQ1 p (List.mem_finRange p)).mono ‹_›))
    refine (hn.bind (d := 2) fun Q2 h2 hQ2 => ?_).weaken (by simp) (fun _ _ h => h)
    refine ((ext_const Q2 true).bind (d := 1) fun Q3 h3 ht => ?_).weaken le_rfl (fun _ _ h => h)
    refine (ext_const Q3 false).weaken le_rfl (fun Q4 h4 hf => ⟨fun p => ?_, fun p => ?_, ?_⟩)
    · exact ((hQ1 p (List.mem_finRange p)).mono h2).mono (h3.trans h4)
    · exact (hQ2 p (List.mem_finRange p)).mono (h3.trans h4)
    · intro b; cases b
      · exact hf
      · exact ht.mono h4
  -- the copy of the predictor
  have h2 : Ext P (2 * n + 2 + C.length) (fun Q =>
      HasWire Q (fun x => output C (moveSeed S i r x)) ∧ (∀ p,
          HasWire Q (fun x => x p))) := by
    refine h1.bind fun Q hPQ ⟨hv, hn, hc⟩ => ?_
    refine (ext_subst C hC hne (fun q => hasWire_moveSeed S i (hinj i) r hv hn hc q)).weaken
      le_rfl (fun R hQR hR => ⟨hR, fun p => (hv p).mono hQR⟩)
  -- the bits of the other blocks
  let g (j : Fin k) (x : Bits n) : Bool :=
    if j = i then false else β j (dxorBlock S (moveSeed S i r x) j)
  have h3 : Ext P (2 * n + 2 + C.length + k * lookupCost a) (fun Q =>
      HasWire Q (fun x => output C (moveSeed S i r x)) ∧ ∀ j,
          HasWire Q (g j)) := by
    refine h2.bind fun Q hPQ ⟨ho, hv⟩ => ?_
    have he := ext_each (P := Q) (List.finRange k) (lookupCost a) (g := g) (fun R hQR j _ => by
      by_cases hji : j = i
      · have : g j = fun _ => false := by funext x; simp [g, hji]
        rw [this]
        exact (ext_const R false).weaken (by simp [lookupCost]) (fun _ _ h => h)
      · let I := univ.filter fun p => ∃ q', S j q' = S i p
        have hI : I.card ≤ a := hdes i j (Ne.symm hji)
        let e : Fin I.card ≃ I := I.equivFin.symm
        let ext' (σ : Bits I.card) : Bits n := fun p =>
          if hp : p ∈ I then σ (I.equivFin ⟨p, hp⟩) else false
        have hl := ext_lookup (P := R) (w := fun t x => x (e t).1)
          (fun t => (hv _).mono hQR) (fun σ => β j (dxorBlock S (moveSeed S i r (ext' σ)) j))
        refine hl.weaken (lookupCost_mono hI) (fun T _ hT => ?_)
        convert hT using 2 with x
        simp only [g, hji, ite_false]
        congr 1
        apply dxorBlock_moveSeed_congr
        intro p hp
        have hpI : p ∈ I := by simp [I, hp]
        simp [ext', hpI, e])
    refine he.weaken (by simp) (fun R hQR hR => ⟨ho.mono hQR, fun j => hR j (List.mem_finRange j)⟩)
  -- the XOR chain and the output gate
  obtain ⟨Q, hPQ, hQlen, hQc, hQ, hall⟩ := h3
  obtain ⟨R, hQR, hRlen, hRc, hR⟩ := ext_xor_foldr (P := Q) (List.finRange k) hall hQ
  obtain ⟨T, hRT, hTc, hTlen, -, hout⟩ := exists_computes_of_hasWire (hRc (hQc hP)) hR
  refine ⟨T, hPQ.trans (hQR.trans hRT), hTc, ?_, ?_, fun x => ?_⟩
  · have := hPQ.length_le; have := hQR.length_le; omega
  · simp only [List.length_finRange] at hRlen; omega
  · rw [hout]

/-! ### Hitting the set where the model is small -/

/-- Splitting a seed into its design part, hash key and hash shift. -/
private def seedEquiv (D n κ : ℕ) :
    Bits D × (Bits (n + κ) × Bits n) ≃ Bits (D + ((n + κ) + n)) where
  toFun w := fun q => Fin.addCases (fun q₁ => w.1 q₁)
    (fun q₂ => Fin.addCases (fun q₃ => w.2.1 q₃) (fun q₄ => w.2.2 q₄) q₂) q
  invFun r := (seedDesign r, seedKey r, seedShift r)
  left_inv w := by
    obtain ⟨r₁, t, b⟩ := w
    refine Prod.ext (funext fun q => ?_) (Prod.ext (funext fun q => ?_) (funext fun q => ?_)) <;>
      simp [seedDesign, seedKey, seedShift]
  right_inv r := by
    funext q
    refine Fin.addCases (fun q₁ => ?_) (fun q₂ => ?_) q
    · simp [seedDesign]
    · refine Fin.addCases (fun q₃ => ?_) (fun q₄ => ?_) q₂
      · simp [seedKey]
      · simp [seedShift]

private lemma seedEquiv_design (D n κ : ℕ) (w : Bits D × (Bits (n + κ) × Bits n)) :
    seedDesign (seedEquiv D n κ w) = w.1 := by
  funext q; simp [seedEquiv, seedDesign]

private lemma seedEquiv_key (D n κ : ℕ) (w : Bits D × (Bits (n + κ) × Bits n)) :
    seedKey (seedEquiv D n κ w) = w.2.1 := by
  funext q; simp [seedEquiv, seedKey]

private lemma seedEquiv_shift (D n κ : ℕ) (w : Bits D × (Bits (n + κ) × Bits n)) :
    seedShift (seedEquiv D n κ w) = w.2.2 := by
  funext q; simp [seedEquiv, seedShift]

/-- Bernoulli's inequality in the form $(1 - \delta)^m \le 1/(1 + m\delta)$. -/
private lemma one_sub_pow_le {δ : ℚ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (m : ℕ) :
    (1 - δ) ^ m * (1 + m * δ) ≤ 1 := by
  have hb : 1 + m * δ ≤ (1 + δ) ^ m := one_add_mul_le_pow (by linarith) m
  have hp : 0 ≤ (1 - δ) ^ m := pow_nonneg (by linarith) m
  calc (1 - δ) ^ m * (1 + m * δ) ≤ (1 - δ) ^ m * (1 + δ) ^ m := mul_le_mul_of_nonneg_left hb hp
    _ = (1 - δ ^ 2) ^ m := by rw [← mul_pow]; ring
    _ ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)

private lemma card_filter_translate {n : ℕ} (c : Bits n) (p : Bits n → Prop) [DecidablePred p] :
    (univ.filter fun z : Bits n => p (fun q => xor (c q) (z q))).card =
      (univ.filter p).card := by
  have hinv : Function.Involutive (fun z : Bits n => fun q => xor (c q) (z q)) := by
    intro z; funext q; simp
  refine Finset.card_nbij' (fun z => fun q => xor (c q) (z q))
    (fun z => fun q => xor (c q) (z q)) ?_ ?_ ?_ ?_
  · intro z hz; simpa using hz
  · intro z hz; simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hz ⊢
    convert hz using 1; exact hinv z
  · intro z _; exact hinv z
  · intro z _; exact hinv z

/-- The expected product of the model's absolute values over the blocks is small. -/
private lemma sum_prod_le {D n κ k : ℕ} (hk0 : 0 < k) (hk : k ≤ 2 ^ κ)
    (S : Fin k → Fin n → Fin D) (V : Bits n → ℚ) (hV0 : ∀ x, 0 ≤ V x) (hV1 : ∀ x, V x ≤ 1)
    (δ : ℚ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hT : δ / 2 * 2 ^ n ≤ ((univ.filter fun x => V x ≤ 1 - δ).card : ℚ)) :
    ∑ r : Bits (D + ((n + κ) + n)), ∏ j, V (dxorBlock S r j) ≤
      12 / (k * δ ^ 2) * 2 ^ (D + ((n + κ) + n)) := by
  classical
  have hkpos : (0 : ℚ) < k := by exact_mod_cast hk0
  let Ω := Bits (n + κ) × Bits n
  have hΩ : (Fintype.card Ω : ℚ) = 2 ^ ((n + κ) + n) := by
    simp [Ω, Fintype.card_prod, Fintype.card_pi, pow_add]
  rw [← Equiv.sum_comp (seedEquiv D n κ), Fintype.sum_prod_type]
  -- bound for one design part
  have inner : ∀ r₁ : Bits D, ∑ ω : Ω, ∏ j,
      V (dxorBlock S (seedEquiv D n κ (r₁, ω)) j) ≤ 12 / (k * δ ^ 2) * Fintype.card Ω := by
    intro r₁
    let w : Fin k → Ω → Bits n := fun j ω => hankel n κ j ω.1 ω.2
    let T : Fin k → Finset (Bits n) := fun j =>
      univ.filter fun z => V (fun q => xor (r₁ (S j q)) (z q)) ≤ 1 - δ
    have hblock : ∀ j ω, dxorBlock S (seedEquiv D n κ (r₁, ω)) j =
        fun q => xor (r₁ (S j q)) (w j ω q) := by
      intro j ω; funext q
      simp only [dxorBlock, seedEquiv_design, seedEquiv_key, seedEquiv_shift, w]
    have hTcard : ∀ j, δ / 2 * 2 ^ n ≤ ((T j).card : ℚ) := by
      intro j
      rw [show (T j).card = (univ.filter fun x => V x ≤ 1 - δ).card from
        card_filter_translate (fun q => r₁ (S j q)) (fun x => V x ≤ 1 - δ)]
      exact hT
    have huni : ∀ j z, (univ.filter fun ω => w j ω = z).card * 2 ^ n = Fintype.card Ω := by
      intro j z
      have := card_hankel_eq n κ j z
      simp only [w, Ω] at this ⊢
      rw [this]
      simp [Fintype.card_prod, Fintype.card_pi, pow_add]
    have hpair : ∀ j j', j ≠ j' → ∀ z z',
        (univ.filter fun ω => w j ω = z ∧ w j' ω = z').card * 2 ^ (2 * n) =
          Fintype.card Ω := by
      intro j j' hjj z z'
      have := card_hankel_pair_eq n κ j j' (lt_of_lt_of_le j.isLt hk)
        (lt_of_lt_of_le j'.isLt hk) (fun h => hjj (Fin.ext h)) z z'
      simp only [w, Ω] at this ⊢
      rw [this]
      simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_bool, prod_const,
        Finset.card_univ, Fintype.card_fin, ← pow_add]
      ring_nf
    have hfew := card_few_hits_le w huni hpair T (δ / 2) (by positivity) hTcard hk0
    -- split the seeds into those with few hits and the rest
    let few := univ.filter fun ω : Ω =>
      (((univ.filter fun j => w j ω ∈ T j).card : ℕ) : ℚ) < k * (δ / 2) / 2
    have hbound : ∀ ω, ∏ j, V (dxorBlock S (seedEquiv D n κ (r₁, ω)) j) ≤
        (if ω ∈ few then 1 else 0) + 4 / (k * δ ^ 2) := by
      intro ω
      have hprod1 : ∏ j, V (dxorBlock S (seedEquiv D n κ (r₁, ω)) j) ≤ 1 :=
        Finset.prod_le_one₀ (fun j _ => hV0 _) (fun j _ => hV1 _)
      by_cases hω : ω ∈ few
      · simp only [hω, ite_true]
        have : 0 ≤ 4 / (k * δ ^ 2) := by positivity
        linarith
      · simp only [hω, ite_false, zero_add]
        simp only [few, mem_filter, mem_univ, true_and, not_lt] at hω
        set m := (univ.filter fun j => w j ω ∈ T j).card
        have hle : ∏ j, V (dxorBlock S (seedEquiv D n κ (r₁, ω)) j) ≤ (1 - δ) ^ m := by
          calc ∏ j, V (dxorBlock S (seedEquiv D n κ (r₁, ω)) j)
              ≤ ∏ j, (if w j ω ∈ T j then 1 - δ else 1) := by
                apply Finset.prod_le_prod₀ (fun j _ => hV0 _)
                intro j _
                rw [hblock]
                split_ifs with hj
                · simpa [T] using hj
                · exact hV1 _
            _ = (1 - δ) ^ m := by
                rw [Finset.prod_ite, prod_const_one, mul_one, prod_const]
        have hb := one_sub_pow_le hδ.le hδ1 m
        have hm : k * δ ^ 2 / 4 ≤ 1 + m * δ := by nlinarith
        have hpos : 0 < k * δ ^ 2 / 4 := by positivity
        have hpow : 0 ≤ (1 - δ) ^ m := pow_nonneg (by linarith) m
        have hkd : (0 : ℚ) < k * δ ^ 2 := by positivity
        have h4 : (1 - δ) ^ m * (k * δ ^ 2) ≤ 4 := by
          nlinarith [mul_le_mul_of_nonneg_left hm hpow]
        rw [le_div_iff₀ hkd]
        exact (mul_le_mul_of_nonneg_right hle hkd.le).trans h4
    calc ∑ ω : Ω, ∏ j, V (dxorBlock S (seedEquiv D n κ (r₁, ω)) j)
        ≤ ∑ ω : Ω, ((if ω ∈ few then 1 else 0) + 4 / (k * δ ^ 2)) :=
          Finset.sum_le_sum (fun ω _ => hbound ω)
      _ = few.card + Fintype.card Ω * (4 / (k * δ ^ 2)) := by
          rw [sum_add_distrib, sum_boole, sum_const, card_univ, nsmul_eq_mul]
          simp [few]
      _ ≤ 4 * Fintype.card Ω / (k * (δ / 2)) + Fintype.card Ω * (4 / (k * δ ^ 2)) := by
          gcongr
      _ ≤ 12 / (k * δ ^ 2) * Fintype.card Ω := by
          have hc : (0 : ℚ) ≤ Fintype.card Ω := by positivity
          rw [show 4 * (Fintype.card Ω : ℚ) / (k * (δ / 2)) = 8 * Fintype.card Ω / (k * δ) by
            field_simp; ring]
          have h8 : 8 * (Fintype.card Ω : ℚ) / (k * δ) ≤ 8 * Fintype.card Ω / (k * δ ^ 2) := by
            apply div_le_div_of_nonneg_left (by positivity) (by positivity)
            nlinarith [mul_nonneg (mul_nonneg hkpos.le hδ.le) (sub_nonneg.mpr hδ1)]
          have : 12 / (k * δ ^ 2) * (Fintype.card Ω : ℚ) =
              8 * Fintype.card Ω / (k * δ ^ 2) + Fintype.card Ω * (4 / (k * δ ^ 2)) := by ring
          linarith
  calc ∑ r₁ : Bits D, ∑ ω : Ω, ∏ j, V (dxorBlock S (seedEquiv D n κ (r₁, ω)) j)
      ≤ ∑ _r₁ : Bits D, 12 / (k * δ ^ 2) * Fintype.card Ω :=
          Finset.sum_le_sum (fun r₁ _ => inner r₁)
    _ = 12 / (k * δ ^ 2) * 2 ^ (D + ((n + κ) + n)) := by
        rw [sum_const, card_univ, nsmul_eq_mul, hΩ]
        simp [Fintype.card_pi, pow_add]
        ring

/-! ### Random signs with the mean of the model -/

private lemma sum_range_sgn (L jv : ℕ) (hj : jv ≤ L) :
    ∑ t ∈ range L, bitSign (decide (t + jv < L)) = 2 * (jv : ℚ) - L := by
  obtain ⟨e, rfl⟩ : ∃ e, L = e + jv := ⟨L - jv, by omega⟩
  rw [Finset.sum_range_add]
  have h1 : ∑ t ∈ range e, bitSign (decide (t + jv < e + jv)) = -(e : ℚ) := by
    rw [Finset.sum_congr rfl (g := fun _ => (-1 : ℚ))]
    · simp
    · intro t ht
      have : t + jv < e + jv := by simp at ht; omega
      simp [bitSign, this]
  have h2 : ∑ t ∈ range jv, bitSign (decide (e + t + jv < e + jv)) = (jv : ℚ) := by
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℚ))]
    · simp
    · intro t _
      have : ¬ (e + t + jv < e + jv) := by omega
      simp [bitSign, this]
  rw [h1, h2]; push_cast; ring

private lemma coin_sum {M : ℕ} (hM : 0 < M) (j : Fin (2 * M + 1)) :
    ∑ t : Fin (2 * M), bitSign (decide (t.val + j.val < 2 * M)) = 2 * M * gridVal M j := by
  have hj : j.val ≤ 2 * M := by have := j.isLt; omega
  rw [Fin.sum_univ_eq_sum_range (fun t => bitSign (decide (t + j.val < 2 * M))) (2 * M),
    sum_range_sgn (2 * M) j.val hj, gridVal]
  have hMq : (0 : ℚ) < M := by exact_mod_cast hM
  field_simp
  push_cast
  ring

private lemma sum_pi_prod {k L : ℕ} (φ : Fin k → Fin L → ℚ) :
    ∑ θ : Fin k → Fin L, ∏ j, φ j (θ j) = ∏ j, ∑ t, φ j t := by
  rw [Finset.prod_univ_sum]
  simp

private lemma gridVal_mul_sgn {M : ℕ} (hM : 0 < M) (j : Fin (2 * M + 1)) :
    gridVal M j * bitSign (decide ((j : ℕ) < M)) = |gridVal M j| := by
  have hpos : (0 : ℚ) < M := by exact_mod_cast hM
  by_cases h : (j : ℕ) < M
  · have hneg : gridVal M j < 0 := by
      rw [gridVal]; apply div_neg_of_neg_of_pos _ hpos
      have : (j.val : ℚ) < M := by exact_mod_cast h
      linarith
    simp [bitSign, h, abs_of_neg hneg]
  · have hnn : 0 ≤ gridVal M j := by
      rw [gridVal]; apply div_nonneg _ hpos.le
      have : (M : ℚ) ≤ j.val := by exact_mod_cast (not_lt.mp h)
      linarith
    simp [bitSign, h, abs_of_nonneg hnn]

private lemma card_bits (n : ℕ) : (Fintype.card (Bits n) : ℚ) = 2 ^ n := by
  simp

/-- **Derandomized XOR lemma.** Let $0 < k \le 2^\kappa$, let $S_0, \dots, S_{k-1}$ be injective
maps from $n$ positions to $D$ positions whose ranges pairwise share at most $a$ positions, let
$0 < \delta \le 1$, let $M \delta \ge 2$, and let
$s_1 \ge M^2 (\mathrm{dt} + 1 + 5(2M + 1)) + 2$ with $\mathrm{dt}$ the test budget of $s$, $D$,
$n$, $\kappa$, $k$, $a$. If every well-formed mod-free circuit with at most $s_1$ gates agrees with
$f$ on at most a $1 - \delta$ fraction of its inputs, then every well-formed mod-free circuit with
at most $s$ gates agrees with the derandomized XOR of $f$ on at most a
$1/2 + (k/M + 12/(k\delta^2))/2$ fraction of the seeds. -/
theorem dxor_agreement {D n κ k a : ℕ} (hk0 : 0 < k) (hk : k ≤ 2 ^ κ)
    (S : Fin k → Fin n → Fin D) (hinj : ∀ j, Function.Injective (S j))
    (hdes : ∀ j j', j ≠ j' → (univ.filter fun q => ∃ q', S j' q' = S j q).card ≤ a)
    (f : Bits n → Bool) (δ : ℚ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (s s₁ M : ℕ)
    (hM : 2 ≤ (M : ℚ) * δ)
    (hs₁ : M ^ 2 * (dxorTest s D n κ k a + 1 + (2 * M + 1) * 5) + 2 ≤ s₁)
    (hard : ∀ C : List (ACGate n), IsCircuit C → C.length ≤ s₁ →
      (agreeCount C f : ℚ) ≤ (1 - δ) * 2 ^ n)
    (C : List (ACGate (D + ((n + κ) + n)))) (hC : IsCircuit C) (hs : C.length ≤ s) :
    (agreeCount C (dxorFun S f) : ℚ) ≤
      (1 / 2 + ((k : ℚ) / M + 12 / (k * δ ^ 2)) / 2) * 2 ^ (D + ((n + κ) + n)) := by
  -- The proof replaces `±f` by random signs with the mean of a low-complexity model of `f`, one
  -- block at a time (the hybrids `Hc i`). Each step is invisible to a test circuit built from `C`,
  -- lookup tables on the at most `a` positions a block shares with the current one, and an XOR
  -- chain, as in the Nisan–Wigderson hybrid argument. Once every block is replaced, the absolute
  -- correlation is at most the expected product of the model's absolute values, which is small
  -- because the hash often visits the set where the model is bounded away from `±1` (Chebyshev).
  classical
  have hMq : (0 : ℚ) < M := by nlinarith
  have hM0 : 0 < M := by exact_mod_cast hMq
  have hkpos : (0 : ℚ) < k := by exact_mod_cast hk0
  have h2N : (0 : ℚ) < 2 ^ (D + ((n + κ) + n)) := by positivity
  have h2n : (0 : ℚ) < 2 ^ n := by positivity
  set dt := dxorTest s D n κ k a with hdt
  have hdt' : dt = s + 2 * (D + 2 * n + κ) + k * (lookupCost a + 6) + 4 := rfl
  have hdt4 : 4 ≤ dt := by omega
  obtain ⟨P, u, hPc, hPlen, ⟨Qs, hPQs, hQsc, hQslt, hQslen, hQscomp⟩, htest⟩ :=
    exists_model n M dt hM0 f
  set U : Bits n → ℚ := fun x => gridVal M (u x) with hU
  set F : Bits n → ℚ := fun x => bitSign (f x) with hF
  -- the model test as a bound on sums
  have htestSum : ∀ Q : List (ACGate n), P <+: Q → IsCircuit Q → P.length < Q.length →
      Q.length + 1 ≤ P.length + dt →
      |∑ x, (F x - U x) * bitSign (output Q x)| ≤ 2 ^ n / M := by
    intro Q h1 h2 h3 h4
    have := htest Q h1 h2 h3 h4
    rw [Finset.expect_eq_sum_div_card, card_univ, card_bits, abs_div, abs_of_pos h2n,
      div_le_iff₀ h2n] at this
    calc _ ≤ 1 / (M : ℚ) * 2 ^ n := this
      _ = 2 ^ n / M := by ring
  -- the mean of the model's absolute value
  have hmean : ∑ x, |U x| ≤ (1 - 2 * δ + 1 / M) * 2 ^ n := by
    have hagree := hard Qs hQsc (by omega)
    rw [agreeCount_eq_of_computes hQscomp] at hagree
    have hcorr : ∑ x, F x * bitSign (decide ((u x : ℕ) < M)) ≤ (1 - 2 * δ) * 2 ^ n := by
      rw [sum_sgn_mul f (fun x => decide ((u x : ℕ) < M)), card_bits]
      linarith
    have ht := htestSum Qs hPQs hQsc hQslt (by omega)
    simp only [output_eq_of_computes hQscomp] at ht
    have hsplit : ∑ x, |U x| = ∑ x, F x * bitSign (decide ((u x : ℕ) < M)) -
        ∑ x, (F x - U x) * bitSign (decide ((u x : ℕ) < M)) := by
      rw [← sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← gridVal_mul_sgn hM0 (u x)]; simp only [hU]; ring
    have := (abs_le.mp ht).1
    rw [hsplit]
    have : (2 : ℚ) ^ n / M = 1 / M * 2 ^ n := by ring
    linarith
  -- the set where the model is bounded away from ±1 is large
  have hT : δ / 2 * 2 ^ n ≤ ((univ.filter fun x => |U x| ≤ 1 - δ).card : ℚ) := by
    set A := univ.filter fun x => ¬ (|U x| ≤ 1 - δ)
    have hsplit : ((univ.filter fun x => |U x| ≤ 1 - δ).card : ℚ) + A.card = 2 ^ n := by
      have := Finset.card_filter_add_card_filter_not (s := univ) (fun x => |U x| ≤ 1 - δ)
      rw [card_univ] at this
      rw [← card_bits n]
      exact_mod_cast this
    have hA : (A.card : ℚ) * (1 - δ) ≤ ∑ x, |U x| := by
      calc (A.card : ℚ) * (1 - δ) = ∑ _x ∈ A, (1 - δ) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ A, |U x| := by
            refine Finset.sum_le_sum fun x hx => ?_
            simp only [A, mem_filter, mem_univ, true_and, not_le] at hx; linarith
        _ ≤ ∑ x, |U x| :=
            Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)
    have h1M : 1 / (M : ℚ) ≤ δ / 2 := by rw [div_le_iff₀ hMq]; linarith
    have hAnn : (0 : ℚ) ≤ A.card := by positivity
    by_contra hcon
    push Not at hcon
    nlinarith [mul_le_mul_of_nonneg_right h1M h2n.le]
  -- hybrids
  let c (i : ℕ) (r : Bits (D + ((n + κ) + n))) (j : Fin k) : ℚ :=
    if j.val < i then U (dxorBlock S r j) else F (dxorBlock S r j)
  let Hc (i : ℕ) : ℚ := ∑ r : Bits (D + ((n + κ) + n)), (∏ j, c i r j) * bitSign (output C r)
  by_cases hne : C = []
  · rw [hne]
    have : agreeCount ([] : List (ACGate (D + ((n + κ) + n)))) (dxorFun S f) = 0 := by
      simp [agreeCount, circuitEval]
    rw [this]; push_cast
    apply mul_nonneg _ h2N.le
    have : 0 ≤ 12 / (k * δ ^ 2) := by positivity
    have : 0 ≤ (k : ℚ) / M := by positivity
    linarith
  -- the last hybrid
  have hlast : |Hc k| ≤ 12 / (k * δ ^ 2) * 2 ^ (D + ((n + κ) + n)) := by
    calc |Hc k| ≤ ∑ r : Bits (D + ((n + κ) + n)), |(∏ j, c k r j) * bitSign (output C r)| :=
        abs_sum_le_sum_abs _ _
      _ = ∑ r : Bits (D + ((n + κ) + n)), ∏ j, |U (dxorBlock S r j)| := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [abs_mul, abs_bitSign, mul_one, abs_prod]
          refine Finset.prod_congr rfl fun j _ => ?_
          simp [c, j.isLt]
      _ ≤ 12 / (k * δ ^ 2) * 2 ^ (D + ((n + κ) + n)) :=
          sum_prod_le hk0 hk S (fun x => |U x|) (fun _ => abs_nonneg _)
            (fun x => abs_gridVal_le_one hM0 (u x)) δ hδ hδ1 hT
  -- one hybrid step
  have hstep : ∀ i (hi : i < k), |Hc i - Hc (i + 1)| ≤ 2 ^ (D + ((n + κ) + n)) / M := by
    intro i hi
    let ii : Fin k := ⟨i, hi⟩
    let β (θ : Fin k → Fin (2 * M)) (j : Fin k) (y : Bits n) : Bool :=
      if j.val < i then decide ((θ j).val + (u y).val < 2 * M) else f y
    let T (θ : Fin k → Fin (2 * M)) (r : Bits (D + ((n + κ) + n))) : Bool := (List.finRange k).foldr
      (fun j acc => xor (if j = ii then false else β θ j (dxorBlock S r j)) acc) (output C r)
    have hdiff : ∀ r, (∏ j, c i r j) - (∏ j, c (i + 1) r j) =
        (F (dxorBlock S r ii) - U (dxorBlock S r ii)) * ∏ j ∈ univ.erase ii, c i r j := by
      intro r
      rw [← mul_prod_erase univ (c i r) (mem_univ ii),
        ← mul_prod_erase univ (c (i + 1) r) (mem_univ ii)]
      have hrest : ∏ j ∈ univ.erase ii, c (i + 1) r j = ∏ j ∈ univ.erase ii, c i r j := by
        refine Finset.prod_congr rfl fun j hj => ?_
        have hji : j.val ≠ i := fun h => ne_of_mem_erase hj (Fin.ext h)
        have : (j.val < i + 1) ↔ (j.val < i) := by omega
        simp only [c, this]
      rw [hrest]
      simp only [c, ii, lt_irrefl, ite_false, Nat.lt_succ_self, ite_true]
      ring
    have hcoin : ∀ r, (2 * M : ℚ) ^ k * ((∏ j ∈ univ.erase ii, c i r j) * bitSign (output C r)) =
        ∑ θ : Fin k → Fin (2 * M), bitSign (T θ r) := by
      intro r
      simp only [T, sgn_foldr, ← List.ofFn_eq_map, List.prod_ofFn]
      rw [← sum_mul]
      let φ (j : Fin k) (t : Fin (2 * M)) : ℚ := if j = ii then 1 else
        if j.val < i then bitSign (decide (t.val + (u (dxorBlock S r j)).val < 2 * M))
        else F (dxorBlock S r j)
      have hθ : ∀ θ : Fin k → Fin (2 * M),
          ∏ j, bitSign (if j = ii then false else β θ j (dxorBlock S r j)) = ∏ j, φ j (θ j) := by
        intro θ
        refine Finset.prod_congr rfl fun j _ => ?_
        by_cases hj : j = ii
        · simp [φ, hj, bitSign]
        · by_cases hlt : j.val < i <;> simp [φ, β, hj, hlt, F]
      simp only [hθ, sum_pi_prod]
      have hφ : ∀ j, ∑ t, φ j t = 2 * M * (if j = ii then 1 else c i r j) := by
        intro j
        by_cases hj : j = ii
        · simp [φ, hj]
        · by_cases hlt : j.val < i
          · simp only [φ, hj, hlt, ite_false, ite_true, c]
            exact coin_sum hM0 _
          · simp [φ, hj, hlt, c]
      simp only [hφ, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
      rw [← mul_prod_erase univ _ (mem_univ ii)]
      simp only [ite_true]
      have hpe : ∏ x ∈ univ.erase ii, (if x = ii then (1 : ℚ) else c i r x) =
          ∏ j ∈ univ.erase ii, c i r j :=
        Finset.prod_congr rfl (fun j hj => by simp [ne_of_mem_erase hj])
      rw [hpe]
      ring
    -- the difference as an average of test correlations
    have hrepr : Hc i - Hc (i + 1) = (1 / (2 * M : ℚ) ^ k) *
        ∑ θ : Fin k → Fin (2 * M), ∑ r : Bits (D + ((n + κ) + n)),
          (F (dxorBlock S r ii) - U (dxorBlock S r ii)) * bitSign (T θ r) := by
      have hpow : (0 : ℚ) < (2 * M : ℚ) ^ k := by positivity
      simp only [Hc, ← sum_sub_distrib, ← sub_mul, hdiff]
      rw [Finset.sum_comm, mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← mul_sum, ← hcoin r]
      field_simp
    have hθbound : ∀ θ : Fin k → Fin (2 * M), |∑ r : Bits (D + ((n + κ) + n)),
        (F (dxorBlock S r ii) - U (dxorBlock S r ii)) * bitSign (T θ r)|
            ≤ 2 ^ (D + ((n + κ) + n)) / M := by
      intro θ
      have hmove := sum_moveSeed S ii
        (fun r => (F (dxorBlock S r ii) - U (dxorBlock S r ii)) * bitSign (T θ r))
      simp only [dxorBlock_moveSeed S ii (hinj ii)] at hmove
      have hinner : ∀ r : Bits (D + ((n + κ) + n)), |∑ x,
          (F x - U x) * bitSign (T θ (moveSeed S ii r x))| ≤
          2 ^ n / M := by
        intro r
        obtain ⟨Q, hPQ, hQc, hlt, hlen, hout⟩ :=
          exists_test (a := a) S hinj hdes ii r (β θ) C hC hne P hPc
        have hle : Q.length + 1 ≤ P.length + dt := by
          have := Nat.mul_add k (lookupCost a) 6
          omega
        have := htestSum Q hPQ hQc hlt hle
        simp only [hout] at this
        exact this
      have habs : |∑ r : Bits (D + ((n + κ) + n)), ∑ x,
          (F x - U x) * bitSign (T θ (moveSeed S ii r x))| ≤
          2 ^ (D + ((n + κ) + n)) * (2 ^ n / M) := by
        calc _ ≤ ∑ r : Bits (D + ((n + κ) + n)), |∑ x,
            (F x - U x) * bitSign (T θ (moveSeed S ii r x))| :=
              abs_sum_le_sum_abs _ _
          _ ≤ ∑ _r : Bits (D + ((n + κ) + n)), (2 : ℚ) ^ n / M :=
              Finset.sum_le_sum fun r _ => hinner r
          _ = 2 ^ (D + ((n + κ) + n)) * (2 ^ n / M) :=
              by rw [sum_const, card_univ, nsmul_eq_mul, card_bits]
      rw [hmove, abs_mul, abs_of_pos h2n] at habs
      have : (2 : ℚ) ^ n * |∑ r : Bits (D + ((n + κ) + n)),
          (F (dxorBlock S r ii) - U (dxorBlock S r ii)) *
          bitSign (T θ r)| ≤ 2 ^ n * (2 ^ (D + ((n + κ) + n)) / M) := by
        have he : (2 : ℚ) ^ (D + ((n + κ) + n)) * (2 ^ n / M)
            = 2 ^ n * (2 ^ (D + ((n + κ) + n)) / M) := by ring
        linarith
      exact le_of_mul_le_mul_left this h2n
    rw [hrepr, abs_mul, abs_of_pos (by positivity)]
    calc 1 / (2 * M : ℚ) ^ k * |∑ θ : Fin k → Fin (2 * M), ∑ r : Bits (D + ((n + κ) + n)),
          (F (dxorBlock S r ii) - U (dxorBlock S r ii)) * bitSign (T θ r)|
        ≤ 1 / (2 * M : ℚ) ^ k * ∑ _θ : Fin k → Fin (2 * M), (2 : ℚ) ^ (D + ((n + κ) + n)) / M := by
          gcongr
          exact (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun θ _ => hθbound θ)
      _ = 2 ^ (D + ((n + κ) + n)) / M := by
          rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast
          field_simp
  -- telescoping
  have htele : ∀ m, m ≤ k → |Hc 0 - Hc m| ≤ m * (2 ^ (D + ((n + κ) + n)) / M) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := hstep m (by omega)
      calc |Hc 0 - Hc (m + 1)| = |(Hc 0 - Hc m) + (Hc m - Hc (m + 1))| := by ring_nf
        _ ≤ |Hc 0 - Hc m| + |Hc m - Hc (m + 1)| := abs_add_le _ _
        _ ≤ m * (2 ^ (D + ((n + κ) + n)) / M) + 2 ^ (D + ((n + κ) + n)) / M := add_le_add h1 h2
        _ = ((m + 1 : ℕ) : ℚ) * (2 ^ (D + ((n + κ) + n)) / M) := by rw [Nat.cast_succ]; ring
  have hfirst :
      Hc 0 = ∑ r : Bits (D + ((n + κ) + n)), bitSign (dxorFun S f r) * bitSign (output C r) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [sgn_dxorFun]
    congr 1
  have hcorr : ∑ r : Bits (D + ((n + κ) + n)), bitSign (dxorFun S f r) * bitSign (output C r) ≤
      ((k : ℚ) / M + 12 / (k * δ ^ 2)) * 2 ^ (D + ((n + κ) + n)) := by
    rw [← hfirst]
    have h1 := htele k le_rfl
    have h2 := (le_abs_self (Hc 0)).trans (abs_sub_abs_le_abs_sub (Hc 0) (Hc k) |>.trans h1 |>
      fun h => by linarith [abs_nonneg (Hc k)] : |Hc 0|
          ≤ k * (2 ^ (D + ((n + κ) + n)) / M) + |Hc k|)
    calc Hc 0 ≤ k * (2 ^ (D + ((n + κ) + n)) / M) + 12 / (k * δ ^ 2) * 2 ^ (D + ((n + κ) + n)) :=
        by linarith
      _ = ((k : ℚ) / M + 12 / (k * δ ^ 2)) * 2 ^ (D + ((n + κ) + n)) := by ring
  rw [sum_sgn_mul, card_bits, ← agreeCount_eq_of_ne_nil hne] at hcorr
  linarith

end Cslib.Complexity.NisanWigderson.Amplification
