/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.InteractiveProofs.TQBFProtocolField
public import CSLibExt.Complexity.InteractiveProofs.TQBFProtocolBits
public import CSLibExt.Complexity.InteractiveProofs.Closure
public import CSLibExt.Complexity.KeyTheorems.TQBFDefs

import CSLibExt.Complexity.InteractiveProofs.OptimalProver
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# Shamir's interactive proof for TQBF

The verifier functions `tqbfVmsg` and `tqbfVdec` of Shamir's interactive proof for TQBF, and the
proof that, granted their polynomial running time and that of the unary round, coin and cap
counts, `tqbfDec ∈ IP`.

## The protocol

The input decodes to a prefix `Q` and a CNF matrix `φ` (otherwise the verifier rejects). Let
`ops = shamirOps Q`, `L = |ops|`, `d = max 2 (numLits φ)` and `p = tqbfPrime Q φ`, the least prime
in `[6 L d + 6, 2 (6 L d + 6)]`. The game has `L` rounds and `L * p` coins; coin block `i` (bits
`i p` to `i p + p - 1`) read in binary mod `p` is the challenge `r_i`.

* In round `i` the verifier sends `[]` for `i = 0` and the `p`-bit binary form of `r_{i-1}`
  otherwise (`tqbfVmsg`); the prover answers with `d + 1` coefficients of `p` bits each.
* At the end (`tqbfVdec`) the verifier checks that `Q` is well formed, then runs `runNat`: from
  the all-zero point and the claim `1`, for each operator `o` with variable `v`, it checks
  `claim = o.reduce (x v) (g 1) (g 0)` for the reply polynomial `g`, sets `x v := r_i` and
  `claim := g r_i`; finally it checks `claim = cnfNat p φ x`. All arithmetic is on natural numbers
  mod `p`.

## Main results

* `runNat_eq_verify`: the natural-number run is the protocol `SumCheck.verify` over `ZMod p`.
* `IPGame_honest`: on true instances the honest prover wins on every coin string, so
  `tqbf_complete` holds: some prover wins on at least two thirds of the coin strings.
* `tqbf_sound`: on false instances every prover wins on at most a third of the coin strings.
* `tqbfDec_mem_IP_of_isPolyTime`: `tqbfDec ∈ IP`, given the polynomial running time of
  `tqbfVmsg`, `tqbfVdec` and of the unary forms of `tqbfRounds`, `tqbfCoins` and `tqbfCap`.

Sources: A. Shamir, "IP = PSPACE", J. ACM 39 (1992), 869-877; C. Lund, L. Fortnow, H. Karloff and
N. Nisan, "Algebraic methods for interactive proof systems", J. ACM 39 (1992), 859-868; S. Arora
and B. Barak, Computational Complexity: A Modern Approach, Cambridge University Press, 2009,
Section 8.3.
-/

@[expose] public section

open Polynomial

namespace Cslib.Complexity.TQBFProtocol

open Cslib.Complexity.QBFArithmetization Cslib.Complexity.SumCheck Cslib.Complexity.Classes
open Cslib.Logic.LegacyPL MetaMathlibExt.Complexity.KeyTheorems.TQBFPSPACEComplete
open MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.TM2Recursive (bitsVal)
open MetaMathlibExt.Complexity.KeyTheorems.SharpPThresholdPSPACE.Internal
  (natToBits natToBits_length)

/-! ### The verifier -/

/-- **The prime of an instance.** For a prefix $Q$ and matrix $\varphi$, with
$L = |\mathrm{shamirOps}\ Q|$ and $d = \max(2, \mathrm{numLits}\ \varphi)$, the prime is
`choosePrime (6 * L * d + 6)`. -/
@[irreducible] def tqbfPrime (Q : List (Bool × ℕ)) (φ : CNF) : ℕ :=
  choosePrime (6 * (shamirOps Q).length * max 2 (numLits φ) + 6)

/-- **Well-formed instance.** `wellFormed Q φ` holds iff the variables of $Q$ are a permutation
of $0, \dots, |Q| - 1$ and every variable of $\varphi$ is less than $|Q|$. -/
def wellFormed (Q : List (Bool × ℕ)) (φ : CNF) : Bool :=
  decide ((Q.map Prod.snd).Perm (List.range Q.length)) &&
    decide (∀ C ∈ φ, ∀ l ∈ C, l.1 < Q.length)

/-- **Challenges.** `challenges p L coins` reads $L$ blocks of $p$ coin bits and reduces each
value mod $p$: `(readChunks p L coins).map (· % p)`. -/
def challenges (p L : ℕ) (coins : List Bool) : List ℕ := (readChunks p L coins).map (· % p)

/-- **Reply coefficients.** `replies p d L t` reads, for each round $i < L$, the prover's reply
`t.getD (2 i + 1) []` as $d + 1$ numbers of $p$ bits. -/
def replies (p d L : ℕ) (t : List (List Bool)) : List (List ℕ) :=
  (List.range L).map fun i => readChunks p (d + 1) (t.getD (2 * i + 1) [])

/-- **The verifier's run mod `p`.** With no operator left, accept iff the claim $c$ equals the
arithmetized formula at the point `xs` mod $p$. With an operator left but no challenge or no reply
left, reject. With operator $o$, challenge $r$ and reply coefficients $g$: accept iff
$c \equiv o.\mathrm{reduce}(x_v, g(1), g(0)) \pmod p$ for the variable $v$ of $o$ and the rest
accepts from the point `xs.set v r` and claim $g(r)$. -/
def runNat (p : ℕ) (φ : CNF) : List ArithOp → List ℕ → ℕ → List ℕ → List (List ℕ) → Bool
  | [], xs, c, _, _ => decide (c % p = cnfNat p φ xs % p)
  | _ :: _, _, _, [], _ => false
  | _ :: _, _, _, _ :: _, [] => false
  | o :: os, xs, c, r :: rs, g :: gs =>
      decide (c % p = reduceNat p o (xs.getD o.var 0) (hornerNat p g 1) (hornerNat p g 0) % p) &&
        runNat p φ os (xs.set o.var r) (hornerNat p g r) rs gs

/-- **The decision on decoded data.** On `none` reject; on `some (Q, φ)` accept iff `Q` is well
formed and `runNat` accepts with $p$ = `tqbfPrime Q φ`, the operators `shamirOps Q`, the
all-zero point of length $|Q|$, the claim $1$, the challenges of `coins` and the replies of the
transcript. -/
def vdecCore : Option (List (Bool × ℕ) × CNF) → List Bool → List (List Bool) → Bool
  | none, _, _ => false
  | some (Q, φ), coins, t =>
    wellFormed Q φ &&
      runNat (tqbfPrime Q φ) φ (shamirOps Q) (List.replicate Q.length 0) 1
        (challenges (tqbfPrime Q φ) (shamirOps Q).length coins)
        (replies (tqbfPrime Q φ) (max 2 (numLits φ)) (shamirOps Q).length t)

/-- **The verifier's decision.** `tqbfVdec (x, coins, t)` is `vdecCore` of the decoding of $x$
as a prefix and a CNF formula, the coins and the transcript. -/
def tqbfVdec (inp : List Bool × List Bool × List (List Bool)) : Bool :=
  vdecCore (bitDecode inp.1) inp.2.1 inp.2.2

/-- **The message on decoded data.** In round $0$, or on `none`, the message is `[]`; in round
$i + 1$ on `some (Q, φ)` it is the $p$-bit form of challenge $i$, with $p$ = `tqbfPrime Q φ`. -/
def vmsgCore : Option (List (Bool × ℕ) × CNF) → List Bool → ℕ → List Bool
  | none, _, _ => []
  | some _, _, 0 => []
  | some (Q, φ), coins, i + 1 =>
    natToBits (tqbfPrime Q φ) ((challenges (tqbfPrime Q φ) (shamirOps Q).length coins).getD i 0)

/-- **The verifier's message.** `tqbfVmsg (x, coins, t)` is `vmsgCore` of the decoding of $x$,
the coins and the round number $|t| / 2$. -/
def tqbfVmsg (inp : List Bool × List Bool × List (List Bool)) : List Bool :=
  vmsgCore (bitDecode inp.1) inp.2.1 (inp.2.2.length / 2)

/-- **Number of rounds.** $|\mathrm{shamirOps}\ Q|$ when $x$ decodes to $(Q, \varphi)$, and $0$
otherwise. -/
def tqbfRounds (x : List Bool) : ℕ :=
  match bitDecode (α := List (Bool × ℕ) × CNF) x with
  | none => 0
  | some (Q, _) => (shamirOps Q).length

/-- **Number of coins.** $|\mathrm{shamirOps}\ Q| \cdot p$ with $p$ = `tqbfPrime Q φ` when $x$
decodes to $(Q, \varphi)$, and $0$ otherwise. -/
def tqbfCoins (x : List Bool) : ℕ :=
  match bitDecode (α := List (Bool × ℕ) × CNF) x with
  | none => 0
  | some (Q, φ) => (shamirOps Q).length * tqbfPrime Q φ

/-- **Message-length cap.** $(\max(2, \mathrm{numLits}\ \varphi) + 1) \cdot p$ with
$p$ = `tqbfPrime Q φ` when $x$ decodes to $(Q, \varphi)$, and $0$ otherwise. -/
def tqbfCap (x : List Bool) : ℕ :=
  match bitDecode (α := List (Bool × ℕ) × CNF) x with
  | none => 0
  | some (Q, φ) => (max 2 (numLits φ) + 1) * tqbfPrime Q φ

/-! ### Decoding facts -/

theorem tqbfVdec_eq (x coins : List Bool) (t : List (List Bool)) :
    tqbfVdec (x, coins, t) = vdecCore (bitDecode x) coins t := rfl

theorem tqbfVmsg_eq (x coins : List Bool) (t : List (List Bool)) :
    tqbfVmsg (x, coins, t) = vmsgCore (bitDecode x) coins (t.length / 2) := rfl

theorem tqbfDec_eq_true_iff {x : List Bool} {Q : List (Bool × ℕ)} {φ : CNF}
    (hx : bitDecode (α := List (Bool × ℕ) × CNF) x = some (Q, φ)) :
    tqbfDec x = true ↔ ((Q.map Prod.snd).Perm (List.range Q.length) ∧
      (∀ clause ∈ φ, ∀ l ∈ clause, l.1 < Q.length) ∧ EvalQBF Q φ (fun _ => false)) := by
  simp only [tqbfDec, hx, decide_eq_true_eq]

theorem tqbfDec_eq_false_of_none {x : List Bool}
    (hx : bitDecode (α := List (Bool × ℕ) × CNF) x = none) : tqbfDec x = false := by
  simp only [tqbfDec, hx]

theorem wellFormed_iff (Q : List (Bool × ℕ)) (φ : CNF) :
    wellFormed Q φ = true ↔ ((Q.map Prod.snd).Perm (List.range Q.length) ∧
      ∀ C ∈ φ, ∀ l ∈ C, l.1 < Q.length) := by
  simp [wellFormed]

theorem var_mem_of_mem_shamirOpsFrom : ∀ (Q : List (Bool × ℕ)) (outer : List ℕ) (o : ArithOp),
    o ∈ shamirOpsFrom outer Q → o.var ∈ outer ∨ o.var ∈ Q.map Prod.snd
  | [], _, _, h => by simp [shamirOpsFrom_nil] at h
  | (e, v) :: rest, outer, o, h => by
    rw [shamirOpsFrom_cons] at h
    simp only [List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · right
      simp
    · simp only [linBlock, List.mem_map] at h
      obtain ⟨w, hw, rfl⟩ := h
      simp only [List.mem_append, List.mem_singleton] at hw
      rcases hw with hw | rfl
      · exact Or.inl hw
      · right
        simp [ArithOp.var]
    · rcases var_mem_of_mem_shamirOpsFrom rest (outer ++ [v]) o h with h' | h'
      · simp only [List.mem_append, List.mem_singleton] at h'
        rcases h' with h' | h'
        · exact Or.inl h'
        · right
          simp [h']
      · right
        exact List.mem_cons_of_mem _ h'

/-- In a well-formed instance the variables of the prefix are distinct and every operator of
Shamir's sequence acts on a variable less than `|Q|`. -/
theorem wellFormed_spec {Q : List (Bool × ℕ)} {φ : CNF} (h : wellFormed Q φ = true) :
    (Q.map Prod.snd).Nodup ∧ ∀ o ∈ shamirOps Q, o.var < Q.length := by
  obtain ⟨hperm, -⟩ := (wellFormed_iff Q φ).1 h
  refine ⟨hperm.nodup_iff.2 List.nodup_range, fun o ho => ?_⟩
  rcases var_mem_of_mem_shamirOpsFrom Q [] o ho with h' | h'
  · simp at h'
  · exact List.mem_range.1 (hperm.mem_iff.1 h')

theorem tqbfPrime_spec (Q : List (Bool × ℕ)) (φ : CNF) :
    (tqbfPrime Q φ).Prime ∧ 6 * (shamirOps Q).length * max 2 (numLits φ) + 6 ≤ tqbfPrime Q φ := by
  have h := choosePrime_spec (K := 6 * (shamirOps Q).length * max 2 (numLits φ) + 6) (by omega)
  unfold tqbfPrime
  exact ⟨h.1, h.2.1⟩

/-! ### Interactive-proof game runs -/

section Game

variable {Vmsg : List Bool × List Bool × List (List Bool) → List Bool}
  {Vdec : List Bool × List Bool × List (List Bool) → Bool} {P : List (List Bool) → List Bool}
  {x coins : List Bool}

/-- **Transcript of a run.** `runT Vmsg P x coins k t` is the transcript after $k$ more rounds
from transcript $t$ when no message is cut off: each round appends the verifier's message
$m = V_{\mathrm{msg}}(x, coins, t)$ and the reply $P(t \mathbin{+\!\!+} [m])$. -/
def runT (Vmsg : List Bool × List Bool × List (List Bool) → List Bool)
    (P : List (List Bool) → List Bool) (x coins : List Bool) :
    ℕ → List (List Bool) → List (List Bool)
  | 0, t => t
  | k + 1, t => runT Vmsg P x coins k (t ++ [Vmsg (x, coins, t), P (t ++ [Vmsg (x, coins, t)])])

theorem vdec_runT_of_IPGame (cap : ℕ) : ∀ (k : ℕ) (t : List (List Bool)),
    IPGame cap Vmsg Vdec P x coins k t = true → Vdec (x, coins, runT Vmsg P x coins k t) = true
  | 0, _, h => h
  | k + 1, t, h => by
    rw [Cslib.Complexity.InteractiveProofs.ipGame_succ] at h
    by_cases hc : (Vmsg (x, coins, t)).length ≤ cap ∧ (P (t ++ [Vmsg (x, coins, t)])).length ≤ cap
    · rw [ite_eq_left hc] at h
      exact vdec_runT_of_IPGame cap k _ h
    · rw [ite_eq_right hc] at h
      exact absurd h Bool.false_ne_true

theorem IPGame_eq_vdec_runT {cap : ℕ} (hm : ∀ t, (Vmsg (x, coins, t)).length ≤ cap)
    (hp : ∀ t, (P t).length ≤ cap) : ∀ (k : ℕ) (t : List (List Bool)),
    IPGame cap Vmsg Vdec P x coins k t = Vdec (x, coins, runT Vmsg P x coins k t)
  | 0, _ => rfl
  | k + 1, t => by
    rw [Cslib.Complexity.InteractiveProofs.ipGame_succ, ite_eq_left ⟨hm t, hp _⟩]
    exact IPGame_eq_vdec_runT hm hp k _

theorem runT_add : ∀ (a b : ℕ) (t : List (List Bool)),
    runT Vmsg P x coins (a + b) t = runT Vmsg P x coins b (runT Vmsg P x coins a t)
  | 0, b, t => by rw [Nat.zero_add]; rfl
  | a + 1, b, t => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    exact runT_add a b (t ++ [Vmsg (x, coins, t), P (t ++ [Vmsg (x, coins, t)])])

theorem length_runT : ∀ (k : ℕ) (t : List (List Bool)),
    (runT Vmsg P x coins k t).length = t.length + 2 * k
  | 0, t => rfl
  | k + 1, t => by
    have h := length_runT k
      (t ++ [Vmsg (x, coins, t), P (t ++ [Vmsg (x, coins, t)])])
    simp only [List.length_append, List.length_cons, List.length_nil] at h
    change (runT Vmsg P x coins k _).length = _
    rw [h]
    omega

theorem runT_prefix : ∀ (k : ℕ) (t : List (List Bool)), ∃ u, runT Vmsg P x coins k t = t ++ u
  | 0, t => ⟨[], (List.append_nil t).symm⟩
  | k + 1, t => by
    obtain ⟨u, hu⟩ := runT_prefix k
      (t ++ [Vmsg (x, coins, t), P (t ++ [Vmsg (x, coins, t)])])
    refine ⟨[Vmsg (x, coins, t), P (t ++ [Vmsg (x, coins, t)])] ++ u, ?_⟩
    rw [← List.append_assoc]
    exact hu

theorem runT_succ (i : ℕ) (t : List (List Bool)) :
    runT Vmsg P x coins (i + 1) t = runT Vmsg P x coins i t ++
      [Vmsg (x, coins, runT Vmsg P x coins i t),
        P (runT Vmsg P x coins i t ++ [Vmsg (x, coins, runT Vmsg P x coins i t)])] :=
  runT_add i 1 t

/-- The reply of round `i` sits at position `2 i + 1` of the final transcript. -/
theorem getD_runT_nil (k i : ℕ) (hi : i < k) :
    (runT Vmsg P x coins k []).getD (2 * i + 1) [] =
      P (runT Vmsg P x coins i [] ++ [Vmsg (x, coins, runT Vmsg P x coins i [])]) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = i + 1 + j := ⟨k - (i + 1), by omega⟩
  obtain ⟨u, hu⟩ := runT_prefix (Vmsg := Vmsg) (P := P) (x := x) (coins := coins) j
    (runT Vmsg P x coins (i + 1) [])
  have hlen : (runT Vmsg P x coins i []).length = 2 * i := by
    rw [length_runT]; simp
  have hlt : 2 * i + 1 < (runT Vmsg P x coins (i + 1) []).length := by
    rw [runT_succ, List.length_append, hlen]
    simp
  rw [runT_add (i + 1) j [], hu, List.getD_append _ _ _ _ hlt, runT_succ,
    List.getD_append_right _ _ _ _ (by omega), hlen, show 2 * i + 1 - 2 * i = 1 by omega]
  rfl

end Game

/-! ### The prover's view -/

/-- **Prover's view, from an accumulator.** `viewAux p P acc []` is `acc`, and
`viewAux p P acc (r :: rs)` is `viewAux p P (acc ++ [P acc, natToBits p r]) rs`. -/
def viewAux (p : ℕ) (P : List (List Bool) → List Bool) :
    List (List Bool) → List ℕ → List (List Bool)
  | acc, [] => acc
  | acc, r :: rs => viewAux p P (acc ++ [P acc, natToBits p r]) rs

/-- **Prover's view.** The transcript the prover $P$ sees before replying in the round after the
challenges $rs$ have been revealed: `viewAux p P [[]] rs`. -/
def view (p : ℕ) (P : List (List Bool) → List Bool) (rs : List ℕ) : List (List Bool) :=
  viewAux p P [[]] rs

theorem viewAux_snoc (p : ℕ) (P : List (List Bool) → List Bool) (r : ℕ) :
    ∀ (rs : List ℕ) (acc : List (List Bool)),
      viewAux p P acc (rs ++ [r]) =
        viewAux p P acc rs ++ [P (viewAux p P acc rs), natToBits p r]
  | [], _ => rfl
  | r' :: rs, acc => viewAux_snoc p P r rs (acc ++ [P acc, natToBits p r'])

theorem length_viewAux (p : ℕ) (P : List (List Bool) → List Bool) :
    ∀ (rs : List ℕ) (acc : List (List Bool)),
      (viewAux p P acc rs).length = acc.length + 2 * rs.length
  | [], _ => by simp [viewAux]
  | r :: rs, acc => by
    rw [viewAux, length_viewAux p P rs]
    simp only [List.length_append, List.length_cons, List.length_nil]
    ring

theorem viewAux_prefix (p : ℕ) (P : List (List Bool) → List Bool) :
    ∀ (rs : List ℕ) (acc : List (List Bool)), ∃ u, viewAux p P acc rs = acc ++ u
  | [], acc => ⟨[], (List.append_nil acc).symm⟩
  | r :: rs, acc => by
    obtain ⟨u, hu⟩ := viewAux_prefix p P rs (acc ++ [P acc, natToBits p r])
    exact ⟨[P acc, natToBits p r] ++ u, by rw [← List.append_assoc]; exact hu⟩

theorem getD_viewAux (p : ℕ) (P : List (List Bool) → List Bool) :
    ∀ (rs : List ℕ) (acc : List (List Bool)) (j : ℕ), j < rs.length →
      (viewAux p P acc rs).getD (acc.length + 2 * j + 1) [] = natToBits p (rs.getD j 0)
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | r :: rs, acc, 0, _ => by
    obtain ⟨u, hu⟩ := viewAux_prefix p P rs (acc ++ [P acc, natToBits p r])
    rw [viewAux, hu, List.getD_append _ _ _ _ (by simp),
      List.getD_append_right _ _ _ _ (by omega), show acc.length + 2 * 0 + 1 - acc.length = 1 by
        omega]
    rfl
  | r :: rs, acc, j + 1, h => by
    have h' : j < rs.length := by simpa using h
    have e := getD_viewAux p P rs (acc ++ [P acc, natToBits p r]) j h'
    simp only [List.length_append, List.length_cons, List.length_nil] at e
    rw [viewAux, show acc.length + 2 * (j + 1) + 1 = acc.length + (0 + 1 + 1) + 2 * j + 1 by
      omega, e]
    rfl

/-- **Residues read from a transcript.** For a transcript $t$ with $|t| = 2 i + 1$, the numbers
encoded by the verifier's messages $t_2, t_4, \dots, t_{2i}$:
`(List.range (t.length / 2)).map fun j => bitsVal (t.getD (2 * j + 2) [])`. -/
def readResidues (t : List (List Bool)) : List ℕ :=
  (List.range (t.length / 2)).map fun j => bitsVal (t.getD (2 * j + 2) [])

theorem length_view (p : ℕ) (P : List (List Bool) → List Bool) (rs : List ℕ) :
    (view p P rs).length = 2 * rs.length + 1 := by
  rw [view, length_viewAux]
  simp only [List.length_cons, List.length_nil]
  ring

theorem readResidues_view (p : ℕ) (P : List (List Bool) → List Bool) (rs : List ℕ)
    (h : ∀ r ∈ rs, r < 2 ^ p) : readResidues (view p P rs) = rs := by
  have hl : (view p P rs).length / 2 = rs.length := by rw [length_view]; omega
  apply List.ext_getElem
  · simp [readResidues, hl]
  · intro n h1 h2
    simp only [readResidues, List.getElem_map, List.getElem_range]
    have e := getD_viewAux p P rs [[]] n h2
    simp only [List.length_cons, List.length_nil] at e
    rw [show 2 * n + 2 = 0 + 1 + 2 * n + 1 by omega, view, e, bitsVal_natToBits,
      List.getD_eq_getElem _ _ h2, Nat.mod_eq_of_lt (h _ (List.getElem_mem h2))]

/-! ### The natural-number run is the protocol over `ZMod p` -/

/-- **Correspondence.** Let $p > 0$. Let every operator of `ops` act on a variable less than $m$,
and let the state $rs_0$ (challenges in `ZMod p` so far) have the point of the value list `xs`, with
$|xs| = m$. Let $rs$ be the remaining challenges and $gs$ the remaining reply coefficients, with
$|rs_0| + |rs| = |ops|$, $|gs| = |rs|$ and at most $d + 1$ coefficients in each reply. Then the run
mod $p$ on the remaining operators from `xs` and claim $c$ is the protocol `verify` over `ZMod p`
from $rs_0$ and claim $c$, for any prover $P$ that answers `coeffPoly gs[i]` after the first $i$
remaining challenges. -/
theorem runNat_eq_verify {p : ℕ} [NeZero p] (d m : ℕ) (P : List (ZMod p) → (ZMod p)[X])
    (ops : List ArithOp) (φ : CNF) (hvar : ∀ o ∈ ops, o.var < m) :
    ∀ (rs : List ℕ) (rs₀ : List (ZMod p)) (xs : List ℕ) (c : ℕ) (gs : List (List ℕ)),
      xs.length = m → natPoint p xs = point ops rs₀ →
      rs₀.length + rs.length = ops.length → gs.length = rs.length →
      (∀ g ∈ gs, g.length ≤ d + 1) →
      (∀ i < rs.length,
        P (rs₀ ++ (rs.map (Nat.cast : ℕ → ZMod p)).take i) = coeffPoly (gs.getD i [])) →
      runNat p φ (ops.drop rs₀.length) xs c rs gs =
        verify d (shamirOp ops) (shamirTruth ops (cnfPoly φ)) P rs₀ (c : ZMod p)
          (rs.map Nat.cast)
  | [], rs₀, xs, c, gs, _, hpt, hlen, hgs, _, _ => by
    have hj : rs₀.length = ops.length := by simpa using hlen
    have hgs' : gs = [] := List.eq_nil_of_length_eq_zero (by simpa using hgs)
    subst hgs'
    rw [List.drop_eq_nil_of_le (by omega), List.map_nil, verify_nil, hj, shamirTruth_length,
      ← hpt, ← natCast_cnfNat, runNat]
    exact decide_eq_decide.2 (ZMod.natCast_eq_natCast_iff' _ _ _).symm
  | r :: rs, rs₀, xs, c, gs, hxs, hpt, hlen, hgs, hglen, hP => by
    obtain ⟨g, gs, rfl⟩ : ∃ g gs', gs = g :: gs' := by
      cases gs with
      | nil => simp at hgs
      | cons g gs' => exact ⟨g, gs', rfl⟩
    have hjlt : rs₀.length < ops.length := by simp at hlen; omega
    have hP0 : P rs₀ = coeffPoly g := by simpa using hP 0 (by simp)
    have hgl : g.length ≤ d + 1 := hglen g (by simp)
    have hv : ops[rs₀.length].var < xs.length := hxs ▸ hvar _ (List.getElem_mem hjlt)
    have hpt' : natPoint p (xs.set ops[rs₀.length].var r) =
        point ops (rs₀ ++ [(r : ZMod p)]) := by
      rw [natPoint_set xs hv, hpt, point_snoc ops rs₀ _ hjlt]
    have ih := runNat_eq_verify d m P ops φ hvar rs (rs₀ ++ [(r : ZMod p)])
      (xs.set ops[rs₀.length].var r) (hornerNat p g r) gs (by simp [hxs]) hpt'
      (by simp at hlen ⊢; omega) (by simpa using hgs)
      (fun g' hg' => hglen g' (by simp [hg'])) (fun i hi => by
        have := hP (i + 1) (by simp; omega)
        simpa [List.take_succ_cons, List.append_assoc] using this)
    have hop : ((reduceNat p ops[rs₀.length] (xs.getD ops[rs₀.length].var 0) (hornerNat p g 1)
        (hornerNat p g 0) : ℕ) : ZMod p) = shamirOp ops rs₀.length rs₀ (coeffPoly g) := by
      rw [natCast_reduceNat, natCast_hornerNat, natCast_hornerNat, shamirOp,
        List.getD_eq_getElem _ _ hjlt, ← hpt]
      simp [natPoint]
    have hA : decide (c % p = reduceNat p ops[rs₀.length] (xs.getD ops[rs₀.length].var 0)
        (hornerNat p g 1) (hornerNat p g 0) % p) =
          decide ((c : ZMod p) = shamirOp ops rs₀.length rs₀ (coeffPoly g)) :=
      decide_eq_decide.2 (by rw [← hop, ZMod.natCast_eq_natCast_iff'])
    have hlen' : (rs₀ ++ [(r : ZMod p)]).length = rs₀.length + 1 := by simp
    rw [hlen'] at ih
    rw [List.drop_eq_getElem_cons hjlt, runNat, ih, List.map_cons, verify_cons, hP0,
      natCast_hornerNat, hA, decide_eq_true (natDegree_coeffPoly_le g hgl), Bool.true_and]

/-! ### Completeness -/

/-- **The honest prover.** On a transcript $t$ in round $i = |t| / 2 < L$, read the challenges
revealed so far from $t$ and answer the $p$-bit coefficients $0, \dots, d$ of Shamir's honest
polynomial of round $i$ at those challenges; answer `[]` in later rounds. -/
noncomputable def honestReply (p : ℕ) (Q : List (Bool × ℕ)) (φ : CNF) (t : List (List Bool)) :
    List Bool :=
  if t.length / 2 < (shamirOps Q).length then
    encodeChunks p (coeffVals (max 2 (numLits φ)) (shamirHonest (F := ZMod p) Q φ (t.length / 2)
      ((readResidues t).map (Nat.cast : ℕ → ZMod p))))
  else []

theorem length_challenges (p L : ℕ) (coins : List Bool) : (challenges p L coins).length = L := by
  simp [challenges]

theorem lt_of_mem_challenges {p L : ℕ} [NeZero p] {coins : List Bool} {r : ℕ}
    (h : r ∈ challenges p L coins) : r < p := by
  simp only [challenges, List.mem_map] at h
  obtain ⟨n, -, rfl⟩ := h
  exact Nat.mod_lt _ (NeZero.pos p)

private theorem take_succ_eq_append {l : List ℕ} {i : ℕ} (h : i < l.length) :
    l.take (i + 1) = l.take i ++ [l.getD i 0] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, List.getD_eq_getElem _ _ h]
  rfl

/-- In the game on a decoded instance, the prover's input in round `i ≤ L` is its view of the
first `i` challenges. -/
theorem runT_append_msg {x : List Bool} {Q : List (Bool × ℕ)} {φ : CNF}
    (hx : bitDecode (α := List (Bool × ℕ) × CNF) x = some (Q, φ))
    (P : List (List Bool) → List Bool) (coins : List Bool) :
    ∀ i ≤ (shamirOps Q).length,
      runT tqbfVmsg P x coins i [] ++ [tqbfVmsg (x, coins, runT tqbfVmsg P x coins i [])] =
        view (tqbfPrime Q φ) P
          ((challenges (tqbfPrime Q φ) (shamirOps Q).length coins).take i)
  | 0, _ => by
    rw [tqbfVmsg_eq, hx]
    simp only [runT, List.length_nil, Nat.zero_div, List.take_zero]
    rfl
  | i + 1, hi => by
    have ih := runT_append_msg hx P coins i (by omega)
    have hm : tqbfVmsg (x, coins, runT tqbfVmsg P x coins (i + 1) []) =
        natToBits (tqbfPrime Q φ)
          ((challenges (tqbfPrime Q φ) (shamirOps Q).length coins).getD i 0) := by
      rw [tqbfVmsg_eq, hx, length_runT]
      simp only [List.length_nil, Nat.zero_add]
      rw [show 2 * (i + 1) / 2 = i + 1 by omega]
      rfl
    rw [hm, runT_succ, take_succ_eq_append (by rw [length_challenges]; omega), view,
      viewAux_snoc, ← view, ← ih]
    simp

theorem replies_runT {x : List Bool} {Q : List (Bool × ℕ)} {φ : CNF}
    (hx : bitDecode (α := List (Bool × ℕ) × CNF) x = some (Q, φ))
    (P : List (List Bool) → List Bool) (coins : List Bool) (d i : ℕ)
    (hi : i < (shamirOps Q).length) :
    (replies (tqbfPrime Q φ) d (shamirOps Q).length
        (runT tqbfVmsg P x coins (shamirOps Q).length [])).getD i [] =
      readChunks (tqbfPrime Q φ) (d + 1) (P (view (tqbfPrime Q φ) P
        ((challenges (tqbfPrime Q φ) (shamirOps Q).length coins).take i))) := by
  rw [replies, List.getD_eq_getElem _ _ (by simpa using hi)]
  simp only [List.getElem_map, List.getElem_range]
  rw [getD_runT_nil _ _ hi, runT_append_msg hx P coins i hi.le]

private theorem map_val_natCast {p : ℕ} [NeZero p] (l : List ℕ) (h : ∀ r ∈ l, r < p) :
    (l.map (Nat.cast : ℕ → ZMod p)).map ZMod.val = l := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id l]
  exact List.map_congr_left fun r hr => by
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt (h r hr)]

/-- **Correspondence for the game on a decoded instance.** If `Q` is well formed, the decision on
the final transcript of a game with prover $P$ is the protocol `verify` over `ZMod p` for any
prover `P'` that, after the first `i` challenges, answers the polynomial of the coefficients the
prover $P$ sent in round `i`. -/
theorem vdecCore_runT_eq_verify {x : List Bool} {Q : List (Bool × ℕ)} {φ : CNF}
    (hx : bitDecode (α := List (Bool × ℕ) × CNF) x = some (Q, φ)) (hwf : wellFormed Q φ = true)
    [NeZero (tqbfPrime Q φ)] (P : List (List Bool) → List Bool) (coins : List Bool)
    (P' : List (ZMod (tqbfPrime Q φ)) → (ZMod (tqbfPrime Q φ))[X])
    (hP' : ∀ i < (shamirOps Q).length,
      P' (((challenges (tqbfPrime Q φ) (shamirOps Q).length coins).map Nat.cast).take i) =
        coeffPoly (readChunks (tqbfPrime Q φ) (max 2 (numLits φ) + 1) (P (view (tqbfPrime Q φ) P
          ((challenges (tqbfPrime Q φ) (shamirOps Q).length coins).take i))))) :
    tqbfVdec (x, coins, runT tqbfVmsg P x coins (shamirOps Q).length []) =
      verify (max 2 (numLits φ)) (shamirOp (shamirOps Q)) (shamirTruth (shamirOps Q) (cnfPoly φ))
        P' [] 1 ((challenges (tqbfPrime Q φ) (shamirOps Q).length coins).map Nat.cast) := by
  obtain ⟨-, hvar⟩ := wellFormed_spec hwf
  rw [tqbfVdec_eq, hx]
  change (wellFormed Q φ && _) = _
  rw [hwf, Bool.true_and]
  have h := runNat_eq_verify (max 2 (numLits φ)) Q.length P' (shamirOps Q) φ hvar
    (challenges (tqbfPrime Q φ) (shamirOps Q).length coins) [] (List.replicate Q.length 0) 1
    (replies (tqbfPrime Q φ) (max 2 (numLits φ)) (shamirOps Q).length
      (runT tqbfVmsg P x coins (shamirOps Q).length []))
    (by simp) (by rw [natPoint_replicate_zero, point_nil]) (by simp [length_challenges])
    (by simp [replies, length_challenges])
    (fun g hg => by
      simp only [replies, List.mem_map, List.mem_range] at hg
      obtain ⟨i, -, rfl⟩ := hg
      simp)
    (fun i hi => by
      rw [length_challenges] at hi
      rw [List.nil_append, hP' i hi, replies_runT hx P coins _ i hi])
  rw [List.length_nil, List.drop_zero, Nat.cast_one] at h
  exact h

theorem honestReply_view {Q : List (Bool × ℕ)} {φ : CNF} [NeZero (tqbfPrime Q φ)]
    (P : List (List Bool) → List Bool) (rs : List ℕ) (hrs : ∀ r ∈ rs, r < tqbfPrime Q φ)
    (hi : rs.length < (shamirOps Q).length) :
    honestReply (tqbfPrime Q φ) Q φ (view (tqbfPrime Q φ) P rs) =
      encodeChunks (tqbfPrime Q φ) (coeffVals (max 2 (numLits φ))
        (shamirHonest (F := ZMod (tqbfPrime Q φ)) Q φ rs.length (rs.map Nat.cast))) := by
  have hl : (view (tqbfPrime Q φ) P rs).length / 2 = rs.length := by rw [length_view]; omega
  have hres : readResidues (view (tqbfPrime Q φ) P rs) = rs :=
    readResidues_view _ P rs fun r hr => (hrs r hr).trans Nat.lt_two_pow_self
  rw [honestReply, hl, ite_eq_left hi, hres]

/-- **Completeness.** Let $x$ decode to a well-formed instance $(Q, \varphi)$ whose quantified
formula is true at the all-false assignment, and write $L$ for the length of `shamirOps Q`,
$p$ for `tqbfPrime Q φ` and $d = \max(2, \mathrm{numLits}\ \varphi)$. Then the honest prover
wins the game with $L$ rounds and cap $(d + 1) p$ on every coin string. -/
theorem IPGame_honest {x : List Bool} {Q : List (Bool × ℕ)} {φ : CNF}
    (hx : bitDecode (α := List (Bool × ℕ) × CNF) x = some (Q, φ)) (hwf : wellFormed Q φ = true)
    (hev : EvalQBF Q φ (fun _ => false)) (coins : List Bool) :
    IPGame ((max 2 (numLits φ) + 1) * tqbfPrime Q φ) tqbfVmsg tqbfVdec
      (honestReply (tqbfPrime Q φ) Q φ) x coins (shamirOps Q).length [] = true := by
  obtain ⟨hprime, -⟩ := tqbfPrime_spec Q φ
  have : Fact (tqbfPrime Q φ).Prime := ⟨hprime⟩
  have : NeZero (tqbfPrime Q φ) := ⟨hprime.ne_zero⟩
  obtain ⟨hnd, -⟩ := wellFormed_spec hwf
  have hH := isHonest_shamir (F := ZMod (tqbfPrime Q φ)) hnd φ
  have hpos : 0 < tqbfPrime Q φ := hprime.pos
  have hm : ∀ t, (tqbfVmsg (x, coins, t)).length ≤ (max 2 (numLits φ) + 1) * tqbfPrime Q φ := by
    intro t
    rw [tqbfVmsg_eq, hx]
    rcases t.length / 2 with _ | i
    · simp [vmsgCore]
    · simp only [vmsgCore, natToBits_length]
      exact Nat.le_mul_of_pos_left _ (by omega)
  have hp : ∀ t, (honestReply (tqbfPrime Q φ) Q φ t).length ≤
      (max 2 (numLits φ) + 1) * tqbfPrime Q φ := by
    intro t
    unfold honestReply
    split_ifs
    · rw [length_encodeChunks, length_coeffVals]
    · simp
  rw [IPGame_eq_vdec_runT hm hp]
  rw [vdecCore_runT_eq_verify hx hwf _ coins
    (honestProver (shamirHonest (F := ZMod (tqbfPrime Q φ)) Q φ))]
  · have hT : shamirTruth (shamirOps Q) (cnfPoly (R := ZMod (tqbfPrime Q φ)) φ)
        ([] : List (ZMod (tqbfPrime Q φ))).length [] = (1 : ZMod (tqbfPrime Q φ)) := by
      rw [List.length_nil, shamirTruth_zero_nil, ite_eq_left hev]
    rw [← hT]
    exact verify_honest hH _ [] (by simp [length_challenges])
  · intro i hi
    have hlt : ∀ r ∈ (challenges (tqbfPrime Q φ) (shamirOps Q).length coins).take i,
        r < tqbfPrime Q φ := fun r hr => lt_of_mem_challenges (List.mem_of_mem_take hr)
    have hti : ((challenges (tqbfPrime Q φ) (shamirOps Q).length coins).take i).length = i := by
      simp [length_challenges]; omega
    rw [honestReply_view _ _ hlt (by omega), hti]
    have hvals : ∀ c ∈ coeffVals (max 2 (numLits φ)) (shamirHonest (F := ZMod (tqbfPrime Q φ))
        Q φ i (((challenges (tqbfPrime Q φ) (shamirOps Q).length coins).take i).map Nat.cast)),
        c % 2 ^ tqbfPrime Q φ = c := fun c hc =>
      Nat.mod_eq_of_lt ((lt_of_mem_coeffVals hc).trans Nat.lt_two_pow_self)
    have hrc := readChunks_encodeChunks (tqbfPrime Q φ)
      (coeffVals (max 2 (numLits φ)) (shamirHonest (F := ZMod (tqbfPrime Q φ))
        Q φ i (((challenges (tqbfPrime Q φ) (shamirOps Q).length coins).take i).map Nat.cast)))
    rw [length_coeffVals, List.map_congr_left hvals, List.map_id'] at hrc
    rw [hrc, coeffPoly_coeffVals _ (hH.natDegree_le i hi _ (by rw [List.length_map, hti])),
      List.map_take]
    simp only [honestProver, List.length_take, List.length_map, length_challenges,
      Nat.min_eq_left hi.le]

/-! ### Soundness -/

theorem readBlocks_eq_challenges (p : ℕ) [NeZero p] : ∀ (m : ℕ) (l : List Bool),
    readBlocks p (fun u => ((bitsVal u : ℕ) : ZMod p)) m l =
      (challenges p m l).map (Nat.cast : ℕ → ZMod p)
  | 0, _ => rfl
  | m + 1, l => by
    rw [readBlocks, readBlocks_eq_challenges p m]
    simp [challenges, readChunks]

private theorem ncard_setOf_eq_card {n : ℕ} (P : (Fin n → Bool) → Prop) [DecidablePred P] :
    Set.ncard {c | P c} = (Finset.univ.filter P).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext c
  simp

/-- **The prover of the protocol behind a game prover.** After challenges $rs$ (in `ZMod p`),
answer the polynomial of the $d + 1$ numbers of $p$ bits that $P$ replies to its view of the
values of $rs$: `coeffPoly (readChunks p (d + 1) (P (view p P (rs.map ZMod.val))))`. -/
noncomputable def absProver (p d : ℕ) (P : List (List Bool) → List Bool) (rs : List (ZMod p)) :
    (ZMod p)[X] :=
  coeffPoly (readChunks p (d + 1) (P (view p P (rs.map ZMod.val))))

/-- **Soundness arithmetic.** If $d > 0$, $6 L d + 6 \le p$ and
$N \le L d (\lfloor 2^p / p \rfloor + 1) 2^{L p - p}$, then $3 N \le 2^{L p}$. -/
private theorem three_mul_le_of_le (L d p N : ℕ) (hd : 0 < d) (hK : 6 * L * d + 6 ≤ p)
    (hle : N ≤ L * d * (2 ^ p / p + 1) * 2 ^ (L * p - p)) : 3 * N ≤ 2 ^ (L * p) := by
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
  have hple : p ≤ L * p := Nat.le_mul_of_pos_left _ hL
  have h1 : p * N ≤ 2 * (L * d) * 2 ^ (L * p) :=
    calc p * N ≤ p * (L * d * (2 ^ p / p + 1) * 2 ^ (L * p - p)) := Nat.mul_le_mul_left _ hle
      _ = L * d * (p * (2 ^ p / p + 1)) * 2 ^ (L * p - p) := by ring
      _ ≤ L * d * (2 * 2 ^ p) * 2 ^ (L * p - p) := by gcongr
      _ = 2 * (L * d) * (2 ^ p * 2 ^ (L * p - p)) := by ring
      _ = 2 * (L * d) * 2 ^ (L * p) := by rw [← pow_add, Nat.add_sub_cancel' hple]
  have h6 : 6 * (L * d) ≤ p := by
    have : 6 * (L * d) = 6 * L * d := by ring
    omega
  have h3 : (2 * (L * d)) * (3 * N) ≤ (2 * (L * d)) * 2 ^ (L * p) :=
    calc (2 * (L * d)) * (3 * N) = 6 * (L * d) * N := by ring
      _ ≤ p * N := Nat.mul_le_mul_right _ h6
      _ ≤ 2 * (L * d) * 2 ^ (L * p) := h1
  exact Nat.le_of_mul_le_mul_left h3 (by positivity)

/-- **Soundness on a decoded instance.** Let $x$ decode to a well-formed instance
$(Q, \varphi)$ whose quantified formula is false at the all-false assignment, and write $L$ for
the length of `shamirOps Q` and $p$ for `tqbfPrime Q φ`. Then for every cap and every prover, the
game with $L$ rounds is won on at most a third of the coin strings of length $L p$. -/
theorem card_IPGame_le {x : List Bool} {Q : List (Bool × ℕ)} {φ : CNF}
    (hx : bitDecode (α := List (Bool × ℕ) × CNF) x = some (Q, φ)) (hwf : wellFormed Q φ = true)
    (hev : ¬ EvalQBF Q φ (fun _ => false)) (cap : ℕ) (P : List (List Bool) → List Bool) :
    3 * (Finset.univ.filter fun coins : Fin ((shamirOps Q).length * tqbfPrime Q φ) → Bool =>
        IPGame cap tqbfVmsg tqbfVdec P x (List.ofFn coins) (shamirOps Q).length [] = true).card ≤
      2 ^ ((shamirOps Q).length * tqbfPrime Q φ) := by
  obtain ⟨hprime, hK⟩ := tqbfPrime_spec Q φ
  have : Fact (tqbfPrime Q φ).Prime := ⟨hprime⟩
  have : NeZero (tqbfPrime Q φ) := ⟨hprime.ne_zero⟩
  obtain ⟨hnd, -⟩ := wellFormed_spec hwf
  have hH := isHonest_shamir (F := ZMod (tqbfPrime Q φ)) hnd φ
  have hsub : (Finset.univ.filter fun coins : Fin ((shamirOps Q).length * tqbfPrime Q φ) → Bool =>
        IPGame cap tqbfVmsg tqbfVdec P x (List.ofFn coins) (shamirOps Q).length [] = true) ⊆
      Finset.univ.filter fun coins : Fin ((shamirOps Q).length * tqbfPrime Q φ) → Bool =>
        verify (max 2 (numLits φ)) (shamirOp (shamirOps Q))
          (shamirTruth (shamirOps Q) (cnfPoly φ))
          (absProver (tqbfPrime Q φ) (max 2 (numLits φ)) P) [] 1
          (readBlocks (tqbfPrime Q φ) (fun u => ((bitsVal u : ℕ) : ZMod (tqbfPrime Q φ)))
            (shamirOps Q).length (List.ofFn coins)) = true := by
    intro coins hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    have hv := vdec_runT_of_IPGame cap _ _ hc
    rw [vdecCore_runT_eq_verify hx hwf P (List.ofFn coins)
      (absProver (tqbfPrime Q φ) (max 2 (numLits φ)) P)] at hv
    · rw [readBlocks_eq_challenges]
      exact hv
    · intro i hi
      have hlt : ∀ r ∈ (challenges (tqbfPrime Q φ) (shamirOps Q).length (List.ofFn coins)).take i,
          r < tqbfPrime Q φ := fun r hr => lt_of_mem_challenges (List.mem_of_mem_take hr)
      rw [absProver, ← List.map_take, map_val_natCast _ hlt]
  have hM : ∀ a : ZMod (tqbfPrime Q φ),
      (Finset.univ.filter fun u : Fin (tqbfPrime Q φ) → Bool =>
        ((bitsVal (List.ofFn u) : ℕ) : ZMod (tqbfPrime Q φ)) = a).card ≤
          2 ^ tqbfPrime Q φ / tqbfPrime Q φ + 1 :=
    card_filter_natCast_bitsVal_le _ _
  have hc : (1 : ZMod (tqbfPrime Q φ)) ≠
      shamirTruth (shamirOps Q) (cnfPoly φ) ([] : List (ZMod (tqbfPrime Q φ))).length [] := by
    rw [List.length_nil, shamirTruth_zero_nil, ite_eq_right hev]
    exact one_ne_zero
  have hcard := card_verify_readBlocks_le hH (absProver (tqbfPrime Q φ) (max 2 (numLits φ)) P)
    (ψ := fun u => ((bitsVal u : ℕ) : ZMod (tqbfPrime Q φ))) hM (shamirOps Q).length
    ((shamirOps Q).length * tqbfPrime Q φ) 0 [] 1 (Nat.add_zero _).symm (by simp) hc
  have hle := (Finset.card_le_card hsub).trans hcard
  exact three_mul_le_of_le _ _ _ _ (Nat.lt_of_lt_of_le (by norm_num) (le_max_left 2 _)) hK hle

/-! ### Membership in IP -/

theorem IPGame_eq_false_of_vdec {cap k : ℕ} {P : List (List Bool) → List Bool}
    {x coins : List Bool} (h : ∀ t, tqbfVdec (x, coins, t) = false) :
    IPGame cap tqbfVmsg tqbfVdec P x coins k [] = false := by
  cases hg : IPGame cap tqbfVmsg tqbfVdec P x coins k []
  · rfl
  · have := vdec_runT_of_IPGame cap k [] hg
    rw [h] at this
    exact absurd this Bool.false_ne_true

/-- **Completeness for `tqbfDec`.** On every input $x$ that `tqbfDec` accepts, some prover $P$
wins the game with cap `tqbfCap x` and `tqbfRounds x` rounds on at least two thirds of the coin
strings in $\{0,1\}^{\mathrm{tqbfCoins}\ x}$:
$3 \cdot |\{c \mid P \text{ wins on } c\}| \ge 2 \cdot 2^{\mathrm{tqbfCoins}\ x}$. The proof takes
the honest prover (`IPGame_honest`). -/
theorem tqbf_complete (x : List Bool) (hx : tqbfDec x = true) :
    ∃ P : List (List Bool) → List Bool,
      3 * Set.ncard {coins : Fin (tqbfCoins x) → Bool |
        IPGame (tqbfCap x) tqbfVmsg tqbfVdec P x (List.ofFn coins) (tqbfRounds x) [] = true} ≥
        2 * 2 ^ (tqbfCoins x) := by
  cases hd : bitDecode (α := List (Bool × ℕ) × CNF) x with
  | none => rw [tqbfDec_eq_false_of_none hd] at hx; exact absurd hx Bool.false_ne_true
  | some i =>
    obtain ⟨Q, φ⟩ := i
    obtain ⟨hperm, hcl, hev⟩ := (tqbfDec_eq_true_iff hd).1 hx
    have hwf : wellFormed Q φ = true := (wellFormed_iff Q φ).2 ⟨hperm, hcl⟩
    refine ⟨honestReply (tqbfPrime Q φ) Q φ, ?_⟩
    have hc : tqbfCap x = (max 2 (numLits φ) + 1) * tqbfPrime Q φ := by
      unfold tqbfCap; rw [hd]
    have hr : tqbfRounds x = (shamirOps Q).length := by unfold tqbfRounds; rw [hd]
    rw [hc, hr]
    have hall : {coins : Fin (tqbfCoins x) → Bool |
        IPGame ((max 2 (numLits φ) + 1) * tqbfPrime Q φ) tqbfVmsg tqbfVdec
          (honestReply (tqbfPrime Q φ) Q φ) x (List.ofFn coins) (shamirOps Q).length [] = true} =
        Set.univ :=
      Set.eq_univ_of_forall fun coins => IPGame_honest hd hwf hev _
    rw [hall, Set.ncard_univ, Nat.card_eq_fintype_card]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    omega

/-- **Soundness for `tqbfDec`.** On every input that `tqbfDec` rejects, every prover wins on at
most a third of the coin strings. -/
theorem tqbf_sound (x : List Bool) (hx : tqbfDec x = false) (P : List (List Bool) → List Bool) :
    3 * Set.ncard {coins : Fin (tqbfCoins x) → Bool |
      IPGame (tqbfCap x) tqbfVmsg tqbfVdec P x (List.ofFn coins) (tqbfRounds x) [] = true} ≤
      2 ^ (tqbfCoins x) := by
  have hempty : (∀ coins : Fin (tqbfCoins x) → Bool, ∀ t,
      tqbfVdec (x, List.ofFn coins, t) = false) →
      3 * Set.ncard {coins : Fin (tqbfCoins x) → Bool |
        IPGame (tqbfCap x) tqbfVmsg tqbfVdec P x (List.ofFn coins) (tqbfRounds x) [] = true} ≤
        2 ^ (tqbfCoins x) := by
    intro h
    have : {coins : Fin (tqbfCoins x) → Bool |
        IPGame (tqbfCap x) tqbfVmsg tqbfVdec P x (List.ofFn coins) (tqbfRounds x) [] = true} =
        ∅ :=
      Set.eq_empty_of_forall_notMem fun coins hc => by
        have hc' : IPGame (tqbfCap x) tqbfVmsg tqbfVdec P x (List.ofFn coins) (tqbfRounds x) [] =
            true := hc
        rw [IPGame_eq_false_of_vdec (h coins)] at hc'
        exact Bool.false_ne_true hc'
    rw [this, Set.ncard_empty]
    simp
  cases hd : bitDecode (α := List (Bool × ℕ) × CNF) x with
  | none =>
    exact hempty fun coins t => by rw [tqbfVdec_eq, hd]; rfl
  | some i =>
    obtain ⟨Q, φ⟩ := i
    cases hwf : wellFormed Q φ with
    | false =>
      exact hempty fun coins t => by
        rw [tqbfVdec_eq, hd]
        change (wellFormed Q φ && _) = false
        rw [hwf, Bool.false_and]
    | true =>
      have hev : ¬ EvalQBF Q φ (fun _ => false) := by
        intro hev
        obtain ⟨hperm, hcl⟩ := (wellFormed_iff Q φ).1 hwf
        rw [(tqbfDec_eq_true_iff hd).2 ⟨hperm, hcl, hev⟩] at hx
        exact Bool.false_ne_true hx.symm
      have hs : tqbfCoins x = (shamirOps Q).length * tqbfPrime Q φ := by
        unfold tqbfCoins; rw [hd]
      have hr : tqbfRounds x = (shamirOps Q).length := by unfold tqbfRounds; rw [hd]
      rw [hr]
      rw [hs]
      rw [ncard_setOf_eq_card]
      exact card_IPGame_le hd hwf hev _ P

/-- **TQBF has interactive proofs** (Shamir; Lund, Fortnow, Karloff and Nisan). Granted that the
verifier functions `tqbfVmsg` and `tqbfVdec` and the unary forms of the round count `tqbfRounds`,
the coin count `tqbfCoins` and the message-length cap `tqbfCap` are polynomial-time, the decision
problem TQBF is in IP. -/
theorem tqbfDec_mem_IP_of_isPolyTime (hmsg : IsPolyTime tqbfVmsg) (hdec : IsPolyTime tqbfVdec)
    (hρ : IsPolyTime fun x => List.replicate (tqbfRounds x) false)
    (hσ : IsPolyTime fun x => List.replicate (tqbfCoins x) false)
    (hκ : IsPolyTime fun x => List.replicate (tqbfCap x) false) :
    tqbfDec ∈ IP :=
  Cslib.Complexity.InteractiveProofs.mem_IP_of_unary tqbfVmsg tqbfVdec tqbfRounds tqbfCoins
    tqbfCap hmsg hdec hρ hσ hκ tqbf_complete tqbf_sound

end Cslib.Complexity.TQBFProtocol
