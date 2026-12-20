/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.GoldwasserSipserDefs
import CSLibExt.Complexity.InteractiveProofs.TQBFProtocol
import CSLibExt.Computability.Complexity.PolynomialEncoding.Arithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Combinators
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Public-coin interactive proofs are interactive proofs

`pubIP_subset_IP`: every decision problem with a public-coin interactive proof has an
interactive proof, `PubIP ⊆ IP`.

The private-coin verifier draws the same coin string. In the round that follows a transcript of
$2i$ entries it reveals the first $(i + 1) k$ coins $\pi$ and sends the bit encoding of the pair
$(\pi, m)$, where $m$ is the public-coin message computed from $\pi$ and the transcript with
every entry replaced by the second component of its decoded pair. Its decision checks that each
such component respects the public-coin length cap and then runs the public-coin decision.

* Completeness: a public-coin prover $P$ becomes the private-coin prover that reads $\pi$ off
  the last message and sends the encoding of $([\,], P(\pi, t))$.
* Soundness: a private-coin prover $P'$ becomes the public-coin prover that, given the revealed
  coins, replays the private-coin run on them; the verifier's messages up to that round only
  read those coins, so the replayed run is the actual one.

Source: S. Goldwasser and M. Sipser, "Private coins versus public coins in interactive proof
systems", Proceedings of the Eighteenth Annual ACM Symposium on Theory of Computing (STOC 1986),
59-68.
-/

namespace Cslib.Complexity.InteractiveProofs.PublicCoin

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.Classes MetaMathlibExt.Complexity.KeyTheorems.GoldwasserSipser
open Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polySize polyEncode)
open Cslib.Complexity.TQBFProtocol (runT runT_succ runT_add runT_prefix length_runT
  vdec_runT_of_IPGame)

-- Verifier queries: an input, a coin string and a transcript.
private abbrev Query := List Bool × List Bool × List (List Bool)

/-! ### Wrapped messages -/

-- The payload of a wrapped message: the second component of its decoded pair.
private def msgOf (e : List Bool) : List Bool := (decodeD e : List Bool × List Bool).2

private theorem msgOf_bitEncode (π m : List Bool) : msgOf (bitEncode (π, m)) = m := by
  simp [msgOf]

private theorem length_bitEncode_pair (π m : List Bool) :
    (bitEncode (π, m)).length = 6 * π.length + 1 + 3 * m.length := by
  rw [encode_prod, List.length_append, length_delimit, length_encode_bits, length_encode_bits]
  omega

/-! ### The private-coin verifier and provers -/

-- The private-coin message: reveal the first `(|t| / 2 + 1) * k(|x|)` coins and wrap them with
-- the public-coin message on the unwrapped transcript.
private def privMsg (k : Polynomial ℕ) (Vmsg : Query → List Bool) (a : Query) : List Bool :=
  bitEncode (a.2.1.take ((a.2.2.length / 2 + 1) * k.eval a.1.length),
    Vmsg (a.1, a.2.1.take ((a.2.2.length / 2 + 1) * k.eval a.1.length), a.2.2.map msgOf))

private theorem privMsg_apply (k : Polynomial ℕ) (Vmsg : Query → List Bool)
    (x c : List Bool) (t : List (List Bool)) :
    privMsg k Vmsg (x, c, t) = bitEncode (c.take ((t.length / 2 + 1) * k.eval x.length),
      Vmsg (x, c.take ((t.length / 2 + 1) * k.eval x.length), t.map msgOf)) :=
  rfl

-- The private-coin decision: every unwrapped entry respects the cap `q(|x|)`, and the
-- public-coin decision accepts the unwrapped transcript.
private def privDec (q : Polynomial ℕ) (Vdec : Query → Bool) (a : Query) : Bool :=
  (a.2.2.map msgOf).all (fun e => decide (e.length ≤ q.eval a.1.length)) &&
    Vdec (a.1, a.2.1, a.2.2.map msgOf)

private theorem privDec_apply (q : Polynomial ℕ) (Vdec : Query → Bool) (x c : List Bool)
    (t : List (List Bool)) :
    privDec q Vdec (x, c, t) = ((t.map msgOf).all (fun e => decide (e.length ≤ q.eval x.length)) &&
      Vdec (x, c, t.map msgOf)) :=
  rfl

-- The last entry of a transcript (the empty bitstring for the empty transcript).
private def lastEntry (t : List (List Bool)) : List Bool := t.foldl (fun _ e => e) []

private theorem lastEntry_append (t : List (List Bool)) (e : List Bool) :
    lastEntry (t ++ [e]) = e := by
  rw [lastEntry, List.foldl_append]
  rfl

-- The private-coin prover of a public-coin prover `P`: read the revealed coins off the last
-- message and wrap the reply of `P` to the unwrapped transcript.
private def privProver (P : List Bool × List (List Bool) → List Bool) (t : List (List Bool)) :
    List Bool :=
  bitEncode (([] : List Bool), P ((decodeD (lastEntry t) : List Bool × List Bool).1, t.map msgOf))

-- The public-coin prover of a private-coin prover `P'`: replay the private-coin run on the
-- revealed coins and unwrap the reply of `P'`.
private def pubProver (k : Polynomial ℕ) (Vmsg : Query → List Bool)
    (P' : List (List Bool) → List Bool) (x : List Bool) (a : List Bool × List (List Bool)) :
    List Bool :=
  msgOf (P' (runT (privMsg k Vmsg) P' x a.1 (a.2.length / 2) [] ++
    [privMsg k Vmsg (x, a.1, runT (privMsg k Vmsg) P' x a.1 (a.2.length / 2) [])]))

private theorem pubProver_apply (k : Polynomial ℕ) (Vmsg : Query → List Bool)
    (P' : List (List Bool) → List Bool) (x π : List Bool) (u : List (List Bool)) :
    pubProver k Vmsg P' x (π, u) = msgOf (P' (runT (privMsg k Vmsg) P' x π (u.length / 2) [] ++
      [privMsg k Vmsg (x, π, runT (privMsg k Vmsg) P' x π (u.length / 2) [])])) :=
  rfl

/-! ### Unfolding the games -/

private theorem pubIPGame_succ (cap chunk : ℕ) (Vmsg : Query → List Bool) (Vdec : Query → Bool)
    (P : List Bool × List (List Bool) → List Bool) (x coins : List Bool) (rounds T : ℕ)
    (t : List (List Bool)) :
    PubIPGame cap chunk Vmsg Vdec P x coins (rounds + 1) T t =
      if (Vmsg (x, coins.take ((T - (rounds + 1) + 1) * chunk), t)).length ≤ cap ∧
          (P (coins.take ((T - (rounds + 1) + 1) * chunk),
            t ++ [Vmsg (x, coins.take ((T - (rounds + 1) + 1) * chunk), t)])).length ≤ cap then
        PubIPGame cap chunk Vmsg Vdec P x coins rounds T
          (t ++ [Vmsg (x, coins.take ((T - (rounds + 1) + 1) * chunk), t),
            P (coins.take ((T - (rounds + 1) + 1) * chunk),
              t ++ [Vmsg (x, coins.take ((T - (rounds + 1) + 1) * chunk), t)])])
      else false :=
  rfl

private theorem ipGame_succ' (cap : ℕ) (Vmsg : Query → List Bool) (Vdec : Query → Bool)
    (P : List (List Bool) → List Bool) (x coins : List Bool) (k : ℕ) (t : List (List Bool)) :
    IPGame cap Vmsg Vdec P x coins (k + 1) t =
      if (Vmsg (x, coins, t)).length ≤ cap ∧ (P (t ++ [Vmsg (x, coins, t)])).length ≤ cap then
        IPGame cap Vmsg Vdec P x coins k (t ++ [Vmsg (x, coins, t), P (t ++ [Vmsg (x, coins, t)])])
      else false :=
  rfl

private theorem game_ite_elim {p : Prop} [Decidable p] {b : Bool}
    (h : (if p then b else false) = true) : p ∧ b = true := by
  by_cases hp : p
  · rw [ite_eq_left hp] at h
    exact ⟨hp, h⟩
  · rw [ite_eq_right hp] at h
    exact absurd h Bool.false_ne_true

private theorem game_ite_intro {p : Prop} [Decidable p] {b : Bool} (hp : p) (hb : b = true) :
    (if p then b else false) = true := by
  rw [ite_eq_left hp]
  exact hb

/-! ### Completeness -/

-- Along a public-coin run, the private-coin game with the wrapped transcript is won whenever
-- the public-coin game is.
private theorem complete_aux (k q : Polynomial ℕ) (Vmsg : Query → List Bool)
    (Vdec : Query → Bool) (P : List Bool × List (List Bool) → List Bool) (x c : List Bool)
    (T cap : ℕ) (hc : c.length = T * k.eval x.length)
    (hcap : 6 * (T * k.eval x.length) + 1 + 3 * q.eval x.length ≤ cap) :
    ∀ (j : ℕ) (t t' : List (List Bool)), j ≤ T → t'.length = 2 * (T - j) →
      t'.map msgOf = t → (∀ e ∈ t, e.length ≤ q.eval x.length) →
      PubIPGame (q.eval x.length) (k.eval x.length) Vmsg Vdec P x c j T t = true →
      IPGame cap (privMsg k Vmsg) (privDec q Vdec) (privProver P) x c j t' = true
  | 0, _, t', _, _, hmap, hle, h => by
    change privDec q Vdec (x, c, t') = true
    rw [privDec_apply, hmap, Bool.and_eq_true, List.all_eq_true]
    exact ⟨fun e he => decide_eq_true (hle e he), h⟩
  | j + 1, t, t', hj, hlen, hmap, hle, h => by
    have hhalf : T - (j + 1) + 1 = t'.length / 2 + 1 := by omega
    rw [pubIPGame_succ, hhalf] at h
    obtain ⟨⟨hm, ha⟩, h⟩ := game_ite_elim h
    have hmsg : privMsg k Vmsg (x, c, t') =
        bitEncode (c.take ((t'.length / 2 + 1) * k.eval x.length),
          Vmsg (x, c.take ((t'.length / 2 + 1) * k.eval x.length), t)) := by
      rw [privMsg_apply, hmap]
    have hrep : privProver P (t' ++ [privMsg k Vmsg (x, c, t')]) =
        bitEncode (([] : List Bool), P (c.take ((t'.length / 2 + 1) * k.eval x.length),
          t ++ [Vmsg (x, c.take ((t'.length / 2 + 1) * k.eval x.length), t)])) := by
      simp only [privProver, lastEntry_append, hmsg, decodeD_bitEncode, List.map_append, hmap,
        List.map_cons, List.map_nil, msgOf_bitEncode]
    have hπ : (c.take ((t'.length / 2 + 1) * k.eval x.length)).length ≤ c.length := by
      rw [List.length_take]
      exact Nat.min_le_right _ _
    rw [ipGame_succ', hrep, hmsg]
    apply game_ite_intro
    · constructor
      · rw [length_bitEncode_pair]
        omega
      · rw [length_bitEncode_pair, List.length_nil]
        omega
    · refine complete_aux k q Vmsg Vdec P x c T cap hc hcap j _ _ (by omega) ?_ ?_ ?_ h
      · simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      · simp only [List.map_append, List.map_cons, List.map_nil, hmap, msgOf_bitEncode]
      · intro e he
        rw [List.mem_append, List.mem_cons, List.mem_cons] at he
        rcases he with he | rfl | rfl | he
        · exact hle e he
        · exact hm
        · exact ha
        · simp at he

/-! ### Soundness -/

private theorem take_take_of_le {c : List Bool} {m n : ℕ} (h : m ≤ n) :
    (c.take n).take m = c.take m := by
  rw [List.take_take, Nat.min_eq_left h]

-- The private-coin message after a transcript of `2 i` entries reads only the first
-- `(i + 1) k(|x|)` coins.
private theorem privMsg_congr (k : Polynomial ℕ) (Vmsg : Query → List Bool) (x : List Bool)
    {c₁ c₂ : List Bool} (t : List (List Bool))
    (h : c₁.take ((t.length / 2 + 1) * k.eval x.length) =
      c₂.take ((t.length / 2 + 1) * k.eval x.length)) :
    privMsg k Vmsg (x, c₁, t) = privMsg k Vmsg (x, c₂, t) := by
  rw [privMsg_apply, privMsg_apply, h]

-- The first `i` rounds of a private-coin run read only the first `i k(|x|)` coins.
private theorem runT_congr (k : Polynomial ℕ) (Vmsg : Query → List Bool)
    (P' : List (List Bool) → List Bool) (x : List Bool) :
    ∀ (i : ℕ) (c₁ c₂ : List Bool), c₁.take (i * k.eval x.length) = c₂.take (i * k.eval x.length) →
      runT (privMsg k Vmsg) P' x c₁ i [] = runT (privMsg k Vmsg) P' x c₂ i []
  | 0, _, _, _ => rfl
  | i + 1, c₁, c₂, h => by
    have hle : i * k.eval x.length ≤ (i + 1) * k.eval x.length :=
      Nat.mul_le_mul (Nat.le_succ i) (le_refl _)
    have h' : c₁.take (i * k.eval x.length) = c₂.take (i * k.eval x.length) := by
      rw [← take_take_of_le (c := c₁) hle, ← take_take_of_le (c := c₂) hle, h]
    have ih := runT_congr k Vmsg P' x i c₁ c₂ h'
    have hm : privMsg k Vmsg (x, c₁, runT (privMsg k Vmsg) P' x c₁ i []) =
        privMsg k Vmsg (x, c₂, runT (privMsg k Vmsg) P' x c₂ i []) := by
      rw [ih]
      apply privMsg_congr
      rw [length_runT, List.length_nil, Nat.zero_add, (by omega : 2 * i / 2 = i)]
      exact h
    rw [runT_succ, runT_succ, hm, ih]

-- The public-coin prover's reply in the round after `j` rounds is the unwrapped reply of the
-- private-coin run.
private theorem pubProver_eq (k : Polynomial ℕ) (Vmsg : Query → List Bool)
    (P' : List (List Bool) → List Bool) (x c : List Bool) (j : ℕ) (m : List Bool) :
    pubProver k Vmsg P' x (c.take ((j + 1) * k.eval x.length),
      (runT (privMsg k Vmsg) P' x c j []).map msgOf ++ [m]) =
    msgOf (P' (runT (privMsg k Vmsg) P' x c j [] ++
      [privMsg k Vmsg (x, c, runT (privMsg k Vmsg) P' x c j [])])) := by
  have hlen : (runT (privMsg k Vmsg) P' x c j []).length = 2 * j := by
    rw [length_runT, List.length_nil, Nat.zero_add]
  have hj : ((runT (privMsg k Vmsg) P' x c j []).map msgOf ++ [m]).length / 2 = j := by
    rw [List.length_append, List.length_map, hlen, List.length_singleton]
    omega
  have hR : runT (privMsg k Vmsg) P' x (c.take ((j + 1) * k.eval x.length)) j [] =
      runT (privMsg k Vmsg) P' x c j [] :=
    runT_congr k Vmsg P' x j _ _
      (take_take_of_le (Nat.mul_le_mul (Nat.le_succ j) (le_refl _)))
  have hV : privMsg k Vmsg (x, c.take ((j + 1) * k.eval x.length),
      runT (privMsg k Vmsg) P' x c j []) =
      privMsg k Vmsg (x, c, runT (privMsg k Vmsg) P' x c j []) := by
    apply privMsg_congr
    rw [hlen, (by omega : 2 * j / 2 = j)]
    exact take_take_of_le (le_refl _)
  rw [pubProver_apply, hj, hR, hV]

-- Along a private-coin run whose final decision accepts, the public-coin game with the
-- replaying prover and the unwrapped transcript is won.
private theorem sound_aux (k q : Polynomial ℕ) (Vmsg : Query → List Bool) (Vdec : Query → Bool)
    (P' : List (List Bool) → List Bool) (x c : List Bool) (T : ℕ)
    (hle : ∀ e ∈ (runT (privMsg k Vmsg) P' x c T []).map msgOf, e.length ≤ q.eval x.length)
    (hdec : Vdec (x, c, (runT (privMsg k Vmsg) P' x c T []).map msgOf) = true) :
    ∀ (n j : ℕ), j + n = T →
      PubIPGame (q.eval x.length) (k.eval x.length) Vmsg Vdec (pubProver k Vmsg P' x) x c n T
        ((runT (privMsg k Vmsg) P' x c j []).map msgOf) = true
  | 0, j, hj => by
    rw [Nat.add_zero] at hj
    rw [hj]
    exact hdec
  | n + 1, j, hj => by
    have hT : T - (n + 1) + 1 = j + 1 := by omega
    have hlen : (runT (privMsg k Vmsg) P' x c j []).length = 2 * j := by
      rw [length_runT, List.length_nil, Nat.zero_add]
    have hm : Vmsg (x, c.take ((j + 1) * k.eval x.length),
        (runT (privMsg k Vmsg) P' x c j []).map msgOf) =
        msgOf (privMsg k Vmsg (x, c, runT (privMsg k Vmsg) P' x c j [])) := by
      rw [privMsg_apply, msgOf_bitEncode, hlen, (by omega : 2 * j / 2 = j)]
    have hsucc : (runT (privMsg k Vmsg) P' x c (j + 1) []).map msgOf =
        (runT (privMsg k Vmsg) P' x c j []).map msgOf ++
          [msgOf (privMsg k Vmsg (x, c, runT (privMsg k Vmsg) P' x c j [])),
            msgOf (P' (runT (privMsg k Vmsg) P' x c j [] ++
              [privMsg k Vmsg (x, c, runT (privMsg k Vmsg) P' x c j [])]))] := by
      rw [runT_succ, List.map_append, List.map_cons, List.map_cons, List.map_nil]
    have hpre : ∀ e ∈ (runT (privMsg k Vmsg) P' x c (j + 1) []).map msgOf,
        e.length ≤ q.eval x.length := by
      intro e he
      apply hle
      obtain ⟨u, hu⟩ := runT_prefix (Vmsg := privMsg k Vmsg) (P := P') (x := x) (coins := c) n
        (runT (privMsg k Vmsg) P' x c (j + 1) [])
      rw [← (by omega : j + 1 + n = T), runT_add, hu, List.map_append]
      exact List.mem_append_left _ he
    rw [pubIPGame_succ, hT, pubProver_eq, hm, ← hsucc]
    apply game_ite_intro
    · constructor
      · apply hpre
        rw [hsucc]
        simp
      · apply hpre
        rw [hsucc]
        simp
    · exact sound_aux k q Vmsg Vdec P' x c T hle hdec n (j + 1) (by omega)

-- A coin string that wins the private-coin game wins the public-coin game with the replaying
-- prover.
private theorem sound_main (k q : Polynomial ℕ) (Vmsg : Query → List Bool) (Vdec : Query → Bool)
    (P' : List (List Bool) → List Bool) (x c : List Bool) (T cap : ℕ)
    (h : IPGame cap (privMsg k Vmsg) (privDec q Vdec) P' x c T [] = true) :
    PubIPGame (q.eval x.length) (k.eval x.length) Vmsg Vdec (pubProver k Vmsg P' x) x c T T [] =
      true := by
  have hv := vdec_runT_of_IPGame cap T [] h
  rw [privDec_apply, Bool.and_eq_true, List.all_eq_true] at hv
  exact sound_aux k q Vmsg Vdec P' x c T (fun e he => of_decide_eq_true (hv.1 e he)) hv.2 T 0
    (Nat.zero_add T)

/-! ### Polynomial time -/

private theorem upoly_eval_fst (p : Polynomial ℕ) : UPoly fun a : Query => p.eval a.1.length :=
  UPoly.comp (f := fun x : List Bool => p.eval x.length) isPolyTime_prod_fst
    ((upoly_length (polySize p)).congr fun x => by simp)

private theorem isPolyTime_msgOf : IsPolyTime msgOf :=
  (PolyDecode.isPolyTime_decodeD (α := List Bool × List Bool)).comp
    (isPolyTime_prod_snd (α := List Bool) (β := List Bool))

private theorem isPolyTime_map_msgOf : IsPolyTime fun a : Query => a.2.2.map msgOf := by
  have ht : IsPolyTime fun a : Query => a.2.2 :=
    (isPolyTime_prod_snd (α := List Bool) (β := List Bool × List (List Bool))).comp
      (isPolyTime_prod_snd (α := List Bool) (β := List (List Bool)))
  have hg : IsPolyTime fun r : Query × List Bool => msgOf r.2 :=
    (isPolyTime_prod_snd (α := Query) (β := List Bool)).comp isPolyTime_msgOf
  exact isPolyTime_map (l := fun a : Query => a.2.2) (g := fun _ e => msgOf e) ht hg

private theorem isPolyTime_privMsg (k : Polynomial ℕ) {Vmsg : Query → List Bool}
    (hV : IsPolyTime Vmsg) : IsPolyTime (privMsg k Vmsg) := by
  have hx : IsPolyTime fun a : Query => a.1 :=
    isPolyTime_prod_fst (α := List Bool) (β := List Bool × List (List Bool))
  have hc : IsPolyTime fun a : Query => a.2.1 :=
    (isPolyTime_prod_snd (α := List Bool) (β := List Bool × List (List Bool))).comp
      (isPolyTime_prod_fst (α := List Bool) (β := List (List Bool)))
  have ht : IsPolyTime fun a : Query => a.2.2 :=
    (isPolyTime_prod_snd (α := List Bool) (β := List Bool × List (List Bool))).comp
      (isPolyTime_prod_snd (α := List Bool) (β := List (List Bool)))
  have hn : UPoly fun a : Query => (a.2.2.length / 2 + 1) * k.eval a.1.length :=
    (((upoly_length ht).div (upoly_const 2)).add (upoly_const 1)).mul (upoly_eval_fst k)
  have hπ : IsPolyTime fun a : Query =>
      a.2.1.take ((a.2.2.length / 2 + 1) * k.eval a.1.length) :=
    isPolyTime_congr (isPolyTime_take hc hn) (fun a => by rw [List.length_replicate])
  have hq : IsPolyTime fun a : Query =>
      ((a.1, a.2.1.take ((a.2.2.length / 2 + 1) * k.eval a.1.length), a.2.2.map msgOf) :
        Query) :=
    isPolyTime_fun_pair hx (isPolyTime_fun_pair hπ isPolyTime_map_msgOf)
  exact (isPolyTime_fun_pair hπ (hq.comp hV)).comp (polyEncode (α := List Bool × List Bool))

private theorem isPolyTime_privDec (q : Polynomial ℕ) {Vdec : Query → Bool}
    (hV : IsPolyTime Vdec) : IsPolyTime (privDec q Vdec) := by
  have hx : IsPolyTime fun a : Query => a.1 :=
    isPolyTime_prod_fst (α := List Bool) (β := List Bool × List (List Bool))
  have hc : IsPolyTime fun a : Query => a.2.1 :=
    (isPolyTime_prod_snd (α := List Bool) (β := List Bool × List (List Bool))).comp
      (isPolyTime_prod_fst (α := List Bool) (β := List (List Bool)))
  have hb : IsPolyTime fun r : Query × List Bool =>
      decide (r.2.length ≤ q.eval r.1.1.length) :=
    isPolyTime_ule (upoly_length (isPolyTime_prod_snd (α := Query) (β := List Bool)))
      (UPoly.comp (f := fun a : Query => q.eval a.1.length)
        (isPolyTime_prod_fst (α := Query) (β := List Bool)) (upoly_eval_fst q))
  have hall : IsPolyTime fun a : Query =>
      (a.2.2.map msgOf).all fun e => decide (e.length ≤ q.eval a.1.length) :=
    isPolyTime_all (l := fun a : Query => a.2.2.map msgOf)
      (p := fun a e => decide (e.length ≤ q.eval a.1.length)) isPolyTime_map_msgOf hb
  have hq : IsPolyTime fun a : Query => ((a.1, a.2.1, a.2.2.map msgOf) : Query) :=
    isPolyTime_fun_pair hx (isPolyTime_fun_pair hc isPolyTime_map_msgOf)
  exact isPolyTime_fun_and hall (hq.comp hV)

/-! ### The inclusion -/

/-- **Public-coin interactive proofs are interactive proofs.** Every decision problem with a
public-coin interactive proof has an interactive proof: $\mathsf{PubIP} \subseteq \mathsf{IP}$.

Given a public-coin proof with $r(n)$ rounds, $k(n)$ fresh coins per round and message length cap
$q(n)$, the interactive proof uses $r(n) k(n)$ coins, $r(n)$ rounds and the cap
$6 (r(n) k(n) + q(n)) + 1$. In each round its verifier sends the coins revealed so far together
with the public-coin message, encoded as a pair, so the prover sees exactly what a public-coin
prover sees.

Source: S. Goldwasser and M. Sipser, "Private coins versus public coins in interactive proof
systems", Proceedings of the Eighteenth Annual ACM Symposium on Theory of Computing (STOC 1986),
59-68. -/
public theorem pubIP_subset_IP : PubIP ⊆ IP := by
  intro L hL
  obtain ⟨r, q, k, Vmsg, Vdec, hVmsg, hVdec, hgame⟩ := hL
  refine ⟨r * k, r, Polynomial.C 6 * (r * k + q) + Polynomial.C 1, privMsg k Vmsg,
    privDec q Vdec, isPolyTime_privMsg k hVmsg, isPolyTime_privDec q hVdec, fun x => ?_⟩
  have hcap : 6 * (r.eval x.length * k.eval x.length) + 1 + 3 * q.eval x.length ≤
      (Polynomial.C 6 * (r * k + q) + Polynomial.C 1).eval x.length := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    omega
  rw [show (r * k).eval x.length = r.eval x.length * k.eval x.length from Polynomial.eval_mul]
  obtain ⟨hyes, hno⟩ := hgame x
  refine ⟨fun hx => ?_, fun hx P' => ?_⟩
  · obtain ⟨P, hP⟩ := hyes hx
    refine ⟨privProver P, ?_⟩
    simp only [ge_iff_le] at hP ⊢
    refine le_trans hP (Nat.mul_le_mul_left 3 (Set.ncard_le_ncard fun coins hcoins => ?_))
    exact complete_aux k q Vmsg Vdec P x (List.ofFn coins) (r.eval x.length) _ (by simp) hcap
      (r.eval x.length) [] [] le_rfl (by simp) rfl (by simp) hcoins
  · refine le_trans ?_ (hno hx (pubProver k Vmsg P' x))
    refine Nat.mul_le_mul_left 3 (Set.ncard_le_ncard fun coins hcoins => ?_)
    exact sound_main k q Vmsg Vdec P' x (List.ofFn coins) _ _ hcoins

end Cslib.Complexity.InteractiveProofs.PublicCoin
