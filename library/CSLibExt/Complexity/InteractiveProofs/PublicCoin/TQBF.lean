/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.InteractiveProofs.PublicCoin.Game
public import CSLibExt.Complexity.InteractiveProofs.PublicCoin.SumCheck
public import CSLibExt.Complexity.InteractiveProofs.TQBFPolyTimeSizes

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# A public-coin interactive proof through Shamir's verifier

Let $f$ be a map of bit strings and $k$ a polynomial. The public-coin verifier built here sends
no messages and, on an input $x$, decides by Shamir's TQBF decision
`Cslib.Complexity.TQBFProtocol.tqbfVdec` on the instance $f(x)$. With $K = k(|x|)$ coins per
round, coin block $0$ is not used and the challenge of sum-check round $i$ is read from the first
$p$ bits of coin block $i + 1$, $p$ being the prime of the instance. Since the prover replies in
round $i$ before block $i + 1$ is revealed, Shamir's protocol stays sound against a prover that
sees the coins.

* `pcVmsg`, `pcVdec`: the verifier.
* `pcVdec_complete`: on a true instance, the honest prover wins on every coin string.
* `card_pcVdec_le`: on a false well-formed instance, every prover wins on at most a third of the
  coin strings.
-/

@[expose] public section

open Polynomial

namespace Cslib.Complexity.InteractiveProofs.PublicCoin

open Cslib.Complexity.Classes MetaMathlibExt.Complexity.KeyTheorems.GoldwasserSipser
open Cslib.Complexity.TQBFProtocol Cslib.Complexity.SumCheck Cslib.Complexity.QBFArithmetization
open Cslib.Complexity.PolynomialEncoding Cslib.Logic.LegacyPL
open MetaMathlibExt.Complexity.KeyTheorems.TQBFPSPACEComplete MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.TM2Recursive (bitsVal)

/-! ### Coin blocks -/

-- The first element of a range map, and the rest shifted by one block.
theorem map_range_succ_drop {α : Type*} (g : List Bool → α) (B m : ℕ) (w : List Bool) :
    (List.range (m + 1)).map (fun i => g (w.drop (i * B))) =
      g w :: (List.range m).map (fun i => g ((w.drop B).drop (i * B))) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · simp
  · apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, List.drop_drop]
    congr 2
    rw [Nat.succ_mul]
    omega

-- The blocks of `w` are the slices of length `B` at multiples of `B`.
theorem readBlocks_eq_map_range (B : ℕ) :
    ∀ (m : ℕ) (w : List Bool),
      readBlocks B id m w = (List.range m).map fun i => (w.drop (i * B)).take B
  | 0, _ => rfl
  | m + 1, w => by
    rw [map_range_succ_drop (fun l => l.take B) B m w, ← readBlocks_eq_map_range B m (w.drop B)]
    rfl

-- A prefix of the blocks is the list of blocks of a prefix count.
theorem take_readBlocks {F : Type*} (B : ℕ) (ψ : List Bool → F) :
    ∀ (m i : ℕ) (l : List Bool), i ≤ m → (readBlocks B ψ m l).take i = readBlocks B ψ i l
  | 0, i, _, h => by
    obtain rfl : i = 0 := by omega
    rfl
  | m + 1, 0, _, _ => rfl
  | m + 1, i + 1, l, h => by
    change (ψ (l.take B) :: readBlocks B ψ m (l.drop B)).take (i + 1) =
      ψ (l.take B) :: readBlocks B ψ i (l.drop B)
    rw [List.take_succ_cons, take_readBlocks B ψ m i (l.drop B) (by omega)]

-- The first `i` blocks depend only on the first `i * B` bits.
theorem readBlocks_take {F : Type*} (B : ℕ) (ψ : List Bool → F) :
    ∀ (i : ℕ) (l : List Bool), readBlocks B ψ i (l.take (i * B)) = readBlocks B ψ i l
  | 0, _ => rfl
  | i + 1, l => by
    change ψ ((l.take ((i + 1) * B)).take B) :: readBlocks B ψ i ((l.take ((i + 1) * B)).drop B) =
      ψ (l.take B) :: readBlocks B ψ i (l.drop B)
    have h1 : B ≤ (i + 1) * B := Nat.le_mul_of_pos_left B (Nat.succ_pos i)
    have h2 : (i + 1) * B - B = i * B := by rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel]
    rw [List.take_take, Nat.min_eq_left h1, List.drop_take, h2, readBlocks_take B ψ i (l.drop B)]

-- The concatenation of the first `i` blocks is the first `i * B` bits.
theorem flatten_readBlocks (B : ℕ) :
    ∀ (i : ℕ) (w : List Bool), (readBlocks B id i w).flatten = w.take (i * B)
  | 0, _ => by simp
  | i + 1, w => by
    change (id (w.take B) :: readBlocks B id i (w.drop B)).flatten = _
    rw [List.flatten_cons, flatten_readBlocks B i (w.drop B), id_eq, ← List.take_add]
    congr 1
    ring

-- Every block of a long enough string has length `B`.
theorem length_of_mem_readBlocks (B : ℕ) :
    ∀ (m : ℕ) (w : List Bool), m * B ≤ w.length → ∀ b ∈ readBlocks B id m w, b.length = B
  | 0, _, _, _, hb => by simp at hb
  | m + 1, w, hw, b, hb => by
    change b ∈ id (w.take B) :: readBlocks B id m (w.drop B) at hb
    rw [Nat.add_mul, Nat.one_mul] at hw
    rcases List.mem_cons.1 hb with rfl | hb
    · simp only [id_eq, List.length_take]
      exact Nat.min_eq_left (by omega)
    · refine length_of_mem_readBlocks B m (w.drop B) ?_ b hb
      rw [List.length_drop]
      omega

-- Reading equal-width chunks of a concatenation of `p`-bit strings.
theorem readChunks_flatten (p : ℕ) :
    ∀ l : List (List Bool), (∀ b ∈ l, b.length = p) →
      readChunks p l.length l.flatten = l.map bitsVal
  | [], _ => rfl
  | b :: l, h => by
    have hb : b.length = p := h b (by simp)
    rw [List.length_cons, List.flatten_cons]
    simp only [readChunks]
    rw [List.take_left' hb, List.drop_left' hb,
      readChunks_flatten p l (fun b' hb' => h b' (List.mem_cons_of_mem _ hb')), List.map_cons]

/-- **Challenges from coin blocks.** For a prime $p$ and a block length $K \ge p$, the challenge
of block $b$ is the number with binary digits the first $p$ bits of $b$, read in
$\mathbb{Z}/p\mathbb{Z}$. -/
def blockChallenge (p : ℕ) (b : List Bool) : ZMod p := ((bitsVal (b.take p) : ℕ) : ZMod p)

/-- **Rearranged coins.** For a block length $K$, a width $p$ and a count $L$, the concatenation
over $i < L$ of the first $p$ bits of coin block $i + 1$, i.e. of the $p$ bits of the coin string
starting at position $(i + 1) K$. -/
def rechunk (K p L : ℕ) (c : List Bool) : List Bool :=
  ((List.range L).map fun i => ((c.drop K).drop (i * K)).take p).flatten

-- The challenges Shamir's decision reads from the rearranged coins are the block challenges.
theorem challenges_rechunk {p K L : ℕ} [NeZero p] (hpK : p ≤ K) {c : List Bool}
    (hc : L * K ≤ (c.drop K).length) :
    (challenges p L (rechunk K p L c)).map (Nat.cast : ℕ → ZMod p) =
      (readBlocks K id L (c.drop K)).map (blockChallenge p) := by
  have hr : rechunk K p L c = ((readBlocks K id L (c.drop K)).map (List.take p)).flatten := by
    rw [rechunk, readBlocks_eq_map_range, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, List.take_take, Nat.min_eq_left hpK]
  have hlen : ∀ b ∈ (readBlocks K id L (c.drop K)).map (List.take p), b.length = p := by
    intro b hb
    obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.1 hb
    rw [List.length_take, length_of_mem_readBlocks K L _ hc b₀ hb₀]
    exact Nat.min_eq_left hpK
  have h := readChunks_flatten p _ hlen
  rw [List.length_map, length_readBlocks] at h
  rw [hr, challenges, h, List.map_map, List.map_map, List.map_map]
  apply List.map_congr_left
  intro b _
  simp only [Function.comp_apply, blockChallenge, ZMod.natCast_mod]

/-- **Fibres of the block challenge.** For $p \le K$, each value of $\mathbb{Z}/p\mathbb{Z}$ is
the challenge of at most $(\lfloor 2^p / p \rfloor + 1) \cdot 2^{K - p}$ blocks of $K$ bits. -/
theorem card_blockChallenge_le {p K : ℕ} [NeZero p] (hpK : p ≤ K) (a : ZMod p) :
    (Finset.univ.filter fun u : Fin K → Bool => blockChallenge p (List.ofFn u) = a).card ≤
      (2 ^ p / p + 1) * 2 ^ (K - p) := by
  obtain ⟨e, rfl⟩ : ∃ e, K = p + e := ⟨K - p, by omega⟩
  rw [Nat.add_sub_cancel_left,
    card_filter_ofFn_append p e (fun l => blockChallenge p l = a)]
  have hψ : ∀ (w : Fin p → Bool) (v : Fin e → Bool),
      blockChallenge p (List.ofFn w ++ List.ofFn v) = ((bitsVal (List.ofFn w) : ℕ) : ZMod p) := by
    intro w v
    rw [blockChallenge, List.take_left' List.length_ofFn]
  simp only [hψ]
  calc _ = ∑ w : Fin p → Bool,
        if ((bitsVal (List.ofFn w) : ℕ) : ZMod p) = a then 2 ^ e else 0 := by
        refine Finset.sum_congr rfl fun w _ => ?_
        split_ifs with h
        · simp [h]
        · simp [h]
    _ = (Finset.univ.filter fun w : Fin p → Bool =>
          ((bitsVal (List.ofFn w) : ℕ) : ZMod p) = a).card * 2 ^ e := by
        rw [Finset.card_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun w _ => ?_
        split_ifs <;> simp
    _ ≤ (2 ^ p / p + 1) * 2 ^ e := Nat.mul_le_mul_right _ (card_filter_natCast_bitsVal_le p p a)

/-- **Soundness arithmetic.** If $d > 0$, $6 L d + 6 \le p$, $p \le E$ and
$N \le L d (\lfloor 2^p / p \rfloor + 1) 2^{E - p}$, then $3 N \le 2^E$. -/
theorem three_mul_le_two_pow (L d p E N : ℕ) (hd : 0 < d) (hK : 6 * L * d + 6 ≤ p)
    (hE : p ≤ E) (hle : N ≤ L * d * (2 ^ p / p + 1) * 2 ^ (E - p)) : 3 * N ≤ 2 ^ E := by
  have hp2 : p < 2 ^ p := Nat.lt_two_pow_self
  have hpM : p * (2 ^ p / p + 1) ≤ 2 * 2 ^ p := by
    have := Nat.mul_div_le (2 ^ p) p
    rw [Nat.mul_add, Nat.mul_one]
    omega
  rcases Nat.eq_zero_or_pos L with hL | hL
  · subst hL
    simp only [zero_mul, Nat.le_zero] at hle
    rw [hle]
    simp
  have h1 : p * N ≤ 2 * (L * d) * 2 ^ E :=
    calc p * N ≤ p * (L * d * (2 ^ p / p + 1) * 2 ^ (E - p)) := Nat.mul_le_mul_left _ hle
      _ = L * d * (p * (2 ^ p / p + 1)) * 2 ^ (E - p) := by ring
      _ ≤ L * d * (2 * 2 ^ p) * 2 ^ (E - p) := by gcongr
      _ = 2 * (L * d) * (2 ^ p * 2 ^ (E - p)) := by ring
      _ = 2 * (L * d) * 2 ^ E := by rw [← pow_add, Nat.add_sub_cancel' hE]
  have h6 : 6 * (L * d) ≤ p := by
    have : 6 * (L * d) = 6 * L * d := by ring
    omega
  have h3 : (2 * (L * d)) * (3 * N) ≤ (2 * (L * d)) * 2 ^ E :=
    calc (2 * (L * d)) * (3 * N) = 6 * (L * d) * N := by ring
      _ ≤ p * N := Nat.mul_le_mul_right _ h6
      _ ≤ 2 * (L * d) * 2 ^ E := h1
  exact Nat.le_of_mul_le_mul_left h3 (by positivity)

/-! ### Shamir's decision on an arbitrary transcript -/

/-- **Shamir's decision as a sum-check run.** Let $y$ decode to a well-formed instance
$(Q, \varphi)$ with prime $p$, $L$ operators and degree bound $d$. For coins $\rho$ and a
transcript $t$, if a prover $P'$ answers, after the first $i < L$ challenges read from $\rho$, the
polynomial with the $d + 1$ coefficients of $p$ bits in $t_{2 i + 1}$, then Shamir's decision on
$(y, \rho, t)$ is the sum-check run against $P'$ from the claim $1$. -/
theorem tqbfVdec_eq_verify {y : List Bool} {Q : List (Bool × ℕ)} {φ : CNF}
    (hy : bitDecode (α := List (Bool × ℕ) × CNF) y = some (Q, φ)) (hwf : wellFormed Q φ = true)
    [NeZero (tqbfPrime Q φ)] (coins : List Bool) (t : List (List Bool))
    (P' : List (ZMod (tqbfPrime Q φ)) → (ZMod (tqbfPrime Q φ))[X])
    (hP' : ∀ i < (shamirOps Q).length,
      P' (((challenges (tqbfPrime Q φ) (shamirOps Q).length coins).map Nat.cast).take i) =
        coeffPoly (readChunks (tqbfPrime Q φ) (max 2 (numLits φ) + 1) (t.getD (2 * i + 1) []))) :
    tqbfVdec (y, coins, t) =
      verify (max 2 (numLits φ)) (shamirOp (shamirOps Q)) (shamirTruth (shamirOps Q) (cnfPoly φ))
        P' [] 1 ((challenges (tqbfPrime Q φ) (shamirOps Q).length coins).map Nat.cast) := by
  obtain ⟨-, hvar⟩ := wellFormed_spec hwf
  have hrep : ∀ i < (shamirOps Q).length,
      (replies (tqbfPrime Q φ) (max 2 (numLits φ)) (shamirOps Q).length t).getD i [] =
        readChunks (tqbfPrime Q φ) (max 2 (numLits φ) + 1) (t.getD (2 * i + 1) []) := by
    intro i hi
    rw [replies, List.getD_eq_getElem _ _ (by simpa using hi)]
    simp only [List.getElem_map, List.getElem_range]
  rw [tqbfVdec_eq, hy]
  change (wellFormed Q φ && _) = _
  rw [hwf, Bool.true_and]
  have h := runNat_eq_verify (max 2 (numLits φ)) Q.length P' (shamirOps Q) φ hvar
    (challenges (tqbfPrime Q φ) (shamirOps Q).length coins) [] (List.replicate Q.length 0) 1
    (replies (tqbfPrime Q φ) (max 2 (numLits φ)) (shamirOps Q).length t)
    (by simp) (by rw [natPoint_replicate_zero, point_nil]) (by simp [length_challenges])
    (by simp [replies, length_challenges])
    (fun g hg => by
      simp only [replies, List.mem_map, List.mem_range] at hg
      obtain ⟨i, -, rfl⟩ := hg
      simp)
    (fun i hi => by
      rw [length_challenges] at hi
      rw [List.nil_append, hP' i hi, hrep i hi])
  rw [List.length_nil, List.drop_zero, Nat.cast_one] at h
  exact h

/-! ### The verifier -/

/-- **The prime of an input.** The prime of Shamir's protocol for the instance $(Q, \varphi)$ when
$y$ decodes to it, and $0$ otherwise. -/
def pcPrime (y : List Bool) : ℕ :=
  if (bitDecode (α := TQBFInst) y).isSome then
    tqbfPrime (decodeD (α := TQBFInst) y).1 (decodeD (α := TQBFInst) y).2
  else 0

/-- **The public-coin verifier's message.** The verifier sends no messages: every message is the
empty string. -/
def pcVmsg : List Bool × List Bool × List (List Bool) → List Bool := fun _ => []

/-- **The public-coin verifier's decision.** For a map $f$ and a polynomial $k$, on input $x$,
coins $\rho$ and transcript $t$, Shamir's decision on the instance $y = f(x)$, the coins
rearranged with block length $k(|x|)$, the width of the prime of $y$ and the number of rounds
of $y$, and the transcript $t$. -/
def pcVdec (f : List Bool → List Bool) (k : Polynomial ℕ)
    (inp : List Bool × List Bool × List (List Bool)) : Bool :=
  tqbfVdec (f inp.1,
    rechunk (k.eval inp.1.length) (pcPrime (f inp.1)) (tqbfRounds (f inp.1)) inp.2.1, inp.2.2)

-- The prime of a decoded input is the prime of its instance.
theorem pcPrime_eq {y : List Bool} {Q : List (Bool × ℕ)} {φ : CNF}
    (hy : bitDecode (α := List (Bool × ℕ) × CNF) y = some (Q, φ)) :
    pcPrime y = tqbfPrime Q φ := by
  simp [pcPrime, decodeD, hy]

-- The number of rounds of a decoded input is the number of operators of its instance.
theorem tqbfRounds_eq {y : List Bool} {Q : List (Bool × ℕ)} {φ : CNF}
    (hy : bitDecode (α := List (Bool × ℕ) × CNF) y = some (Q, φ)) :
    tqbfRounds y = (shamirOps Q).length := by
  unfold tqbfRounds
  rw [hy]

-- The message-length cap of a decoded input.
theorem tqbfCap_eq {y : List Bool} {Q : List (Bool × ℕ)} {φ : CNF}
    (hy : bitDecode (α := List (Bool × ℕ) × CNF) y = some (Q, φ)) :
    tqbfCap y = (max 2 (numLits φ) + 1) * tqbfPrime Q φ := by
  unfold tqbfCap
  rw [hy]

/-- **The prover of the sum-check protocol behind a public-coin prover.** For block length $K$,
prime $p$, degree bound $d$, a public-coin prover $P$, an input $x$ and coin block $0$ equal to
$u$: after the coin blocks $bs$, the polynomial with the $d + 1$ coefficients of $p$ bits that
$P$ replies to the coins $u \mathbin{+\!\!+} bs$ and the transcript of the first $|bs|$ rounds
followed by the empty message. -/
noncomputable def rawProver (K p d : ℕ) (P : List Bool × List (List Bool) → List Bool)
    (x u : List Bool) (bs : List (List Bool)) : (ZMod p)[X] :=
  coeffPoly (readChunks p (d + 1) (P (u ++ bs.flatten,
    runT (revealMsg K pcVmsg) (revealProver K P (u ++ bs.flatten)) x (u ++ bs.flatten)
      bs.length [] ++ [[]])))

/-- **The honest public-coin prover.** For block length $K$, prime $p$ and instance
$(Q, \varphi)$, in round $i = \lfloor |t| / 2 \rfloor$ below the number of operators, given the
revealed coins $\pi$, reply with the $p$-bit coefficients of Shamir's honest polynomial of round
$i$ at the challenges of the first $i$ blocks after block $0$ of $\pi$; reply with the empty
string in later rounds. -/
noncomputable def honestPub (K p : ℕ) (Q : List (Bool × ℕ)) (φ : CNF)
    (inp : List Bool × List (List Bool)) : List Bool :=
  if inp.2.length / 2 < (shamirOps Q).length then
    encodeChunks p (coeffVals (max 2 (numLits φ)) (shamirHonest (F := ZMod p) Q φ
      (inp.2.length / 2) ((readBlocks K id (inp.2.length / 2) (inp.1.drop K)).map
        (blockChallenge p))))
  else []

-- The reply of round `i` in a run with the silent verifier.
theorem getD_runT_pc (K : ℕ) (P : List Bool × List (List Bool) → List Bool) (x c : List Bool)
    {T i : ℕ} (hi : i < T) :
    (runT (revealMsg K pcVmsg) (revealProver K P c) x c T []).getD (2 * i + 1) [] =
      P (c.take ((i + 1) * K),
        runT (revealMsg K pcVmsg) (revealProver K P c) x c i [] ++ [[]]) := by
  rw [getD_runT_nil _ _ hi]
  have hl := length_runT (Vmsg := revealMsg K pcVmsg) (P := revealProver K P c) (x := x)
    (coins := c) i []
  simp only [List.length_nil, Nat.zero_add] at hl
  have h2 : (2 * i + 1) / 2 = i := by omega
  simp only [revealProver, List.length_append, List.length_singleton, hl, h2]
  rfl

-- The coins revealed in round `i` are block `0` and the first `i` later blocks.
theorem take_eq_append_flatten {K : ℕ} {u v : List Bool} (hu : u.length = K) {m i : ℕ}
    (hi : i ≤ m) :
    (u ++ v).take ((i + 1) * K) = u ++ ((readBlocks K id m v).take i).flatten := by
  rw [take_readBlocks K id m i v hi, flatten_readBlocks,
    show (i + 1) * K = K + i * K by ring, List.take_add,
    List.take_left' hu, List.drop_left' hu]

/-! ### Soundness -/

/-- **Soundness arithmetic for the public-coin verifier.** If $d > 0$, $6 L d + 6 \le p$,
$p \le K$ and $L \le T'$, then
$3 \cdot 2^K \cdot L d (\lfloor 2^p / p \rfloor + 1) 2^{K - p} 2^{T' K - K} \le 2^{K + T' K}$. -/
theorem three_mul_pc_bound_le (L d p K T' : ℕ) (hd : 0 < d) (hK6 : 6 * L * d + 6 ≤ p)
    (hp : p ≤ K) (hLT : L ≤ T') :
    3 * (2 ^ K * (L * d * ((2 ^ p / p + 1) * 2 ^ (K - p)) * 2 ^ (T' * K - K))) ≤
      2 ^ (K + T' * K) := by
  refine three_mul_le_two_pow L d p (K + T' * K) _ hd hK6 (by omega) ?_
  rcases Nat.eq_zero_or_pos L with h0 | h0
  · subst h0
    simp
  · have hKT : K ≤ T' * K := Nat.le_mul_of_pos_left K (by omega)
    have hexp : K + (K - p) + (T' * K - K) = K + T' * K - p := by omega
    apply le_of_eq
    calc 2 ^ K * (L * d * ((2 ^ p / p + 1) * 2 ^ (K - p)) * 2 ^ (T' * K - K))
        = L * d * (2 ^ p / p + 1) * (2 ^ K * 2 ^ (K - p) * 2 ^ (T' * K - K)) := by ring
      _ = L * d * (2 ^ p / p + 1) * 2 ^ (K + T' * K - p) := by
        rw [← pow_add, ← pow_add, hexp]

/-- **A won game is an accepting sum-check run.** Let $f(x)$ decode to a well-formed instance
$(Q, \varphi)$ with prime $p \le K = k(|x|)$, let $u$ have length $K$ and $v$ length $T' K$ with
$T'$ at least the number $L$ of operators. If a public-coin prover $P$ wins the game with $T' + 1$
rounds on the coins $u \mathbin{+\!\!+} v$, then the sum-check run against the prover of coin
blocks behind $P$ accepts the first $L$ blocks of $v$ from the claim $1$. -/
theorem verifyRaw_of_pubIPGame {f : List Bool → List Bool} {k : Polynomial ℕ} {x : List Bool}
    {Q : List (Bool × ℕ)} {φ : CNF}
    (hd : bitDecode (α := List (Bool × ℕ) × CNF) (f x) = some (Q, φ))
    (hwf : wellFormed Q φ = true) (cap T' : ℕ) (hLT : (shamirOps Q).length ≤ T')
    (hp : tqbfPrime Q φ ≤ k.eval x.length) (P : List Bool × List (List Bool) → List Bool)
    {u v : List Bool} (hu : u.length = k.eval x.length) (hv : v.length = T' * k.eval x.length)
    (hgame : PubIPGame cap (k.eval x.length) pcVmsg (pcVdec f k) P x (u ++ v) (T' + 1) (T' + 1)
      [] = true) :
    verifyRaw (max 2 (numLits φ)) (shamirOp (shamirOps Q)) (shamirTruth (shamirOps Q) (cnfPoly φ))
      (blockChallenge (tqbfPrime Q φ))
      (rawProver (k.eval x.length) (tqbfPrime Q φ) (max 2 (numLits φ)) P x u) [] 1
      (readBlocks (k.eval x.length) id (shamirOps Q).length v) = true := by
  obtain ⟨hprime, -⟩ := tqbfPrime_spec Q φ
  have : NeZero (tqbfPrime Q φ) := ⟨hprime.ne_zero⟩
  rw [pubIPGame_eq_IPGame cap (k.eval x.length) pcVmsg (pcVdec f k) P x (u ++ v) (T' + 1)
    (T' + 1) [] (by simp)] at hgame
  have hv2 := vdec_runT_of_IPGame cap (T' + 1) [] hgame
  change tqbfVdec (f x, rechunk (k.eval x.length) (pcPrime (f x)) (tqbfRounds (f x)) (u ++ v),
    _) = true at hv2
  rw [pcPrime_eq hd, tqbfRounds_eq hd] at hv2
  have hcK : (u ++ v).drop (k.eval x.length) = v := List.drop_left' hu
  have hch : (challenges (tqbfPrime Q φ) (shamirOps Q).length
      (rechunk (k.eval x.length) (tqbfPrime Q φ) (shamirOps Q).length (u ++ v))).map
        (Nat.cast : ℕ → ZMod (tqbfPrime Q φ)) =
      (readBlocks (k.eval x.length) id (shamirOps Q).length v).map
        (blockChallenge (tqbfPrime Q φ)) := by
    have h := challenges_rechunk (L := (shamirOps Q).length) (c := u ++ v) hp (by
      rw [hcK, hv]
      exact Nat.mul_le_mul_right _ hLT)
    rwa [hcK] at h
  have hlen : (readBlocks (k.eval x.length) id (shamirOps Q).length v).length =
      (shamirOps Q).length := length_readBlocks _ _ _ _
  rw [tqbfVdec_eq_verify hd hwf _ _ (fun rs => rawProver (k.eval x.length) (tqbfPrime Q φ)
    (max 2 (numLits φ)) P x u
      ((readBlocks (k.eval x.length) id (shamirOps Q).length v).take rs.length)) ?_, hch] at hv2
  · have hrel := verify_eq_verifyRaw (d := max 2 (numLits φ)) (Op := shamirOp (shamirOps Q))
      (T := shamirTruth (shamirOps Q) (cnfPoly φ)) (ψ := blockChallenge (tqbfPrime Q φ))
      (fun rs => rawProver (k.eval x.length) (tqbfPrime Q φ) (max 2 (numLits φ)) P x u
        ((readBlocks (k.eval x.length) id (shamirOps Q).length v).take rs.length))
      (rawProver (k.eval x.length) (tqbfPrime Q φ) (max 2 (numLits φ)) P x u)
      (readBlocks (k.eval x.length) id (shamirOps Q).length v) [] 1 (fun i hi => by
        simp only [List.nil_append, List.length_map, List.length_take, Nat.min_eq_left hi.le])
    simp only [List.map_nil] at hrel
    rw [← hrel]
    exact hv2
  · intro i hi
    rw [hch]
    simp only [List.length_take, List.length_map, hlen, Nat.min_eq_left hi.le]
    rw [getD_runT_pc (k.eval x.length) P x (u ++ v) (by omega : i < T' + 1), rawProver,
      ← take_eq_append_flatten hu (by omega : i ≤ (shamirOps Q).length), List.length_take, hlen,
      Nat.min_eq_left hi.le]
    have hN : ((u ++ v).take ((i + 1) * k.eval x.length)).take (i * k.eval x.length) =
        (u ++ v).take (i * k.eval x.length) := by
      rw [List.take_take, Nat.min_eq_left (Nat.mul_le_mul_right _ (by omega : i ≤ i + 1))]
    rw [runT_reveal_congr (k.eval x.length) pcVmsg P x hN i [] (by simp) (by simp)]

/-- **Soundness of the public-coin verifier.** Let $f(x)$ decode to a well-formed instance
$(Q, \varphi)$ whose quantified formula is false, with prime $p \le K = k(|x|)$, and let the
number $T$ of rounds exceed the number of operators. Then every public-coin prover wins the game
with cap $c$, $K$ coins per round and $T$ rounds on at most a third of the coin strings. -/
theorem card_pcVdec_le {f : List Bool → List Bool} {k : Polynomial ℕ} {x : List Bool}
    {Q : List (Bool × ℕ)} {φ : CNF}
    (hd : bitDecode (α := List (Bool × ℕ) × CNF) (f x) = some (Q, φ))
    (hwf : wellFormed Q φ = true) (hev : ¬ EvalQBF Q φ (fun _ => false)) (cap T : ℕ)
    (hT : (shamirOps Q).length + 1 ≤ T) (hp : tqbfPrime Q φ ≤ k.eval x.length)
    (P : List Bool × List (List Bool) → List Bool) :
    3 * (Finset.univ.filter fun c : Fin (T * k.eval x.length) → Bool =>
      PubIPGame cap (k.eval x.length) pcVmsg (pcVdec f k) P x (List.ofFn c) T T [] = true).card ≤
      2 ^ (T * k.eval x.length) := by
  obtain ⟨hprime, hK6⟩ := tqbfPrime_spec Q φ
  have : Fact (tqbfPrime Q φ).Prime := ⟨hprime⟩
  have : NeZero (tqbfPrime Q φ) := ⟨hprime.ne_zero⟩
  obtain ⟨hnd, -⟩ := wellFormed_spec hwf
  have hH := isHonest_shamir (F := ZMod (tqbfPrime Q φ)) hnd φ
  have hdpos : 0 < max 2 (numLits φ) := Nat.lt_of_lt_of_le (by norm_num) (le_max_left 2 _)
  obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
  have hLT : (shamirOps Q).length ≤ T' := by omega
  have hc1 : (1 : ZMod (tqbfPrime Q φ)) ≠ shamirTruth (shamirOps Q) (cnfPoly φ)
      ([] : List (List Bool)).length
        (([] : List (List Bool)).map (blockChallenge (tqbfPrime Q φ))) := by
    rw [List.length_nil, List.map_nil, shamirTruth_zero_nil, ite_eq_right hev]
    exact one_ne_zero
  have key : ∀ n, n = k.eval x.length + T' * k.eval x.length →
      3 * (Finset.univ.filter fun c : Fin n → Bool =>
        PubIPGame cap (k.eval x.length) pcVmsg (pcVdec f k) P x (List.ofFn c) (T' + 1) (T' + 1)
          [] = true).card ≤ 2 ^ n := by
    intro n hn
    subst hn
    rw [card_filter_ofFn_append (k.eval x.length) (T' * k.eval x.length)
      (fun l => PubIPGame cap (k.eval x.length) pcVmsg (pcVdec f k) P x l (T' + 1) (T' + 1) [] =
        true)]
    have hu : ∀ u : Fin (k.eval x.length) → Bool,
        (Finset.univ.filter fun v : Fin (T' * k.eval x.length) → Bool =>
          PubIPGame cap (k.eval x.length) pcVmsg (pcVdec f k) P x (List.ofFn u ++ List.ofFn v)
            (T' + 1) (T' + 1) [] = true).card ≤
          (shamirOps Q).length * max 2 (numLits φ) *
            ((2 ^ tqbfPrime Q φ / tqbfPrime Q φ + 1) *
              2 ^ (k.eval x.length - tqbfPrime Q φ)) *
            2 ^ (T' * k.eval x.length - k.eval x.length) := by
      intro u
      have hsub : (Finset.univ.filter fun v : Fin (T' * k.eval x.length) → Bool =>
          PubIPGame cap (k.eval x.length) pcVmsg (pcVdec f k) P x (List.ofFn u ++ List.ofFn v)
            (T' + 1) (T' + 1) [] = true) ⊆
          Finset.univ.filter fun v : Fin (T' * k.eval x.length) → Bool =>
            verifyRaw (max 2 (numLits φ)) (shamirOp (shamirOps Q))
              (shamirTruth (shamirOps Q) (cnfPoly φ)) (blockChallenge (tqbfPrime Q φ))
              (rawProver (k.eval x.length) (tqbfPrime Q φ) (max 2 (numLits φ)) P x
                (List.ofFn u)) [] 1
              (readBlocks (k.eval x.length) id (shamirOps Q).length (List.ofFn v)) = true := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        exact verifyRaw_of_pubIPGame hd hwf cap T' hLT hp P List.length_ofFn List.length_ofFn hv
      exact (Finset.card_le_card hsub).trans (card_verifyRaw_le hH
        (rawProver (k.eval x.length) (tqbfPrime Q φ) (max 2 (numLits φ)) P x (List.ofFn u))
        (card_blockChallenge_le hp) (shamirOps Q).length (T' * k.eval x.length)
        (T' * k.eval x.length - (shamirOps Q).length * k.eval x.length) [] 1
        (by have := Nat.mul_le_mul_right (k.eval x.length) hLT; omega) (by simp) hc1)
    have hsum := Finset.sum_le_card_nsmul Finset.univ _ _ fun u _ => hu u
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      smul_eq_mul] at hsum
    exact le_trans (Nat.mul_le_mul_left 3 hsum)
      (three_mul_pc_bound_le _ _ _ _ _ hdpos hK6 hp hLT)
  exact key ((T' + 1) * k.eval x.length) (by ring)

/-! ### Completeness -/

/-- **Completeness of the public-coin verifier.** Let $f(x)$ decode to a well-formed instance
$(Q, \varphi)$ whose quantified formula is true, with prime $p \le K = k(|x|)$, let the number
$T$ of rounds exceed the number of operators and let the cap be at least $(d + 1) p$. Then the
honest prover wins the game on every coin string of length $T K$. -/
theorem pcVdec_complete {f : List Bool → List Bool} {k : Polynomial ℕ} {x : List Bool}
    {Q : List (Bool × ℕ)} {φ : CNF}
    (hd : bitDecode (α := List (Bool × ℕ) × CNF) (f x) = some (Q, φ))
    (hwf : wellFormed Q φ = true) (hev : EvalQBF Q φ (fun _ => false)) (cap T : ℕ)
    (hT : (shamirOps Q).length + 1 ≤ T) (hp : tqbfPrime Q φ ≤ k.eval x.length)
    (hcap : (max 2 (numLits φ) + 1) * tqbfPrime Q φ ≤ cap) (c : List Bool)
    (hc : c.length = T * k.eval x.length) :
    PubIPGame cap (k.eval x.length) pcVmsg (pcVdec f k)
      (honestPub (k.eval x.length) (tqbfPrime Q φ) Q φ) x c T T [] = true := by
  obtain ⟨hprime, -⟩ := tqbfPrime_spec Q φ
  have : Fact (tqbfPrime Q φ).Prime := ⟨hprime⟩
  have : NeZero (tqbfPrime Q φ) := ⟨hprime.ne_zero⟩
  obtain ⟨hnd, -⟩ := wellFormed_spec hwf
  have hH := isHonest_shamir (F := ZMod (tqbfPrime Q φ)) hnd φ
  have hm : ∀ t, (revealMsg (k.eval x.length) pcVmsg (x, c, t)).length ≤ cap :=
    fun _ => Nat.zero_le _
  have hrep : ∀ t, (revealProver (k.eval x.length)
      (honestPub (k.eval x.length) (tqbfPrime Q φ) Q φ) c t).length ≤ cap := by
    intro t
    simp only [revealProver, honestPub]
    split_ifs
    · rw [length_encodeChunks, length_coeffVals]
      exact hcap
    · exact Nat.zero_le _
  rw [pubIPGame_eq_IPGame cap (k.eval x.length) pcVmsg (pcVdec f k) _ x c T T [] (by simp),
    IPGame_eq_vdec_runT hm hrep]
  change tqbfVdec (f x, rechunk (k.eval x.length) (pcPrime (f x)) (tqbfRounds (f x)) c, _) = true
  rw [pcPrime_eq hd, tqbfRounds_eq hd]
  have hcK : (shamirOps Q).length * k.eval x.length ≤ (c.drop (k.eval x.length)).length := by
    rw [List.length_drop, hc]
    have : (shamirOps Q).length * k.eval x.length + k.eval x.length ≤ T * k.eval x.length := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hT
    omega
  have hch := challenges_rechunk hp hcK
  rw [tqbfVdec_eq_verify hd hwf _ _ (honestProver (shamirHonest (F := ZMod (tqbfPrime Q φ)) Q φ)),
    hch]
  · have hT1 : shamirTruth (shamirOps Q) (cnfPoly (R := ZMod (tqbfPrime Q φ)) φ)
        ([] : List (ZMod (tqbfPrime Q φ))).length [] = (1 : ZMod (tqbfPrime Q φ)) := by
      rw [List.length_nil, shamirTruth_zero_nil, ite_eq_left hev]
    rw [← hT1]
    exact verify_honest hH _ [] (by simp)
  · intro i hi
    rw [hch, ← List.map_take, take_readBlocks (k.eval x.length) id (shamirOps Q).length i _ hi.le,
      getD_runT_pc (k.eval x.length) _ x c (by omega : i < T)]
    have hl := length_runT (Vmsg := revealMsg (k.eval x.length) pcVmsg)
      (P := revealProver (k.eval x.length) (honestPub (k.eval x.length) (tqbfPrime Q φ) Q φ) c)
      (x := x) (coins := c) i []
    simp only [List.length_nil, Nat.zero_add] at hl
    have h2 : (2 * i + 1) / 2 = i := by omega
    have hdrop : (c.take ((i + 1) * k.eval x.length)).drop (k.eval x.length) =
        (c.drop (k.eval x.length)).take (i * k.eval x.length) := by
      rw [List.drop_take, Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel]
    simp only [honestPub, List.length_append, List.length_singleton, hl, h2, hi, ↓reduceIte,
      hdrop, readBlocks_take]
    have hvals : ∀ v ∈ coeffVals (max 2 (numLits φ))
        (shamirHonest (F := ZMod (tqbfPrime Q φ)) Q φ i
          ((readBlocks (k.eval x.length) id i (c.drop (k.eval x.length))).map
            (blockChallenge (tqbfPrime Q φ)))), v % 2 ^ tqbfPrime Q φ = v := fun v hv =>
      Nat.mod_eq_of_lt ((lt_of_mem_coeffVals hv).trans Nat.lt_two_pow_self)
    have hrc := readChunks_encodeChunks (tqbfPrime Q φ) (coeffVals (max 2 (numLits φ))
      (shamirHonest (F := ZMod (tqbfPrime Q φ)) Q φ i
        ((readBlocks (k.eval x.length) id i (c.drop (k.eval x.length))).map
          (blockChallenge (tqbfPrime Q φ)))))
    rw [length_coeffVals, List.map_congr_left hvals, List.map_id'] at hrc
    have hlen : ((readBlocks (k.eval x.length) id i (c.drop (k.eval x.length))).map
        (blockChallenge (tqbfPrime Q φ))).length = i := by
      rw [List.length_map, length_readBlocks]
    rw [hrc, coeffPoly_coeffVals _ (hH.natDegree_le i hi _ hlen)]
    simp only [honestProver, hlen]

end Cslib.Complexity.InteractiveProofs.PublicCoin
