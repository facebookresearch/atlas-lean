/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.InteractiveProofs.TQBFProtocolField

/-!
# Sum-check soundness against provers that see the raw coins

In the sum-check protocol of `Cslib.Complexity.SumCheck` the prover is a function of the
challenges revealed so far. In a public-coin game the prover sees the coin blocks themselves,
from which the challenges are computed by a map $\psi$ that need not be injective. This file runs
the protocol against such a prover, a function of the list of coin blocks revealed so far, and
proves the same soundness bound as `Cslib.Complexity.TQBFProtocol.card_verify_readBlocks_le`.

* `verifyRaw`: the verifier's run against a prover of coin blocks.
* `verify_eq_verifyRaw`: it agrees with `Cslib.Complexity.SumCheck.verify` along a run where the
  two provers answer alike.
* `card_verifyRaw_le`: soundness.
-/

@[expose] public section

open Polynomial

namespace Cslib.Complexity.InteractiveProofs.PublicCoin

open Cslib.Complexity.SumCheck Cslib.Complexity.TQBFProtocol

/-- **Counting bit vectors by a prefix.** The number of bit vectors of length $B + n$ whose list
satisfies a predicate $p$ is the sum, over the vectors $u$ of length $B$, of the number of
vectors $v$ of length $n$ with $p(u \mathbin{+\!\!+} v)$. -/
theorem card_filter_ofFn_append (B n : ℕ) (p : List Bool → Prop) [DecidablePred p] :
    (Finset.univ.filter fun f : Fin (B + n) → Bool => p (List.ofFn f)).card =
      ∑ u : Fin B → Bool,
        (Finset.univ.filter fun v : Fin n → Bool => p (List.ofFn u ++ List.ofFn v)).card := by
  calc _ = ∑ f : Fin (B + n) → Bool, if p (List.ofFn f) then 1 else 0 := Finset.card_filter _ _
    _ = ∑ x : (Fin B → Bool) × (Fin n → Bool),
          if p (List.ofFn (Fin.append x.1 x.2)) then 1 else 0 :=
        (Fintype.sum_equiv (Fin.appendEquiv B n) _ _ fun _ => rfl).symm
    _ = ∑ u : Fin B → Bool, ∑ v : Fin n → Bool,
          if p (List.ofFn (Fin.append u v)) then 1 else 0 := Fintype.sum_prod_type _
    _ = _ := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [List.ofFn_fin_append]

section Raw

variable {F : Type*} [Semiring F] [DecidableEq F]

/-- **Verifier run against a prover of coin blocks.** For a degree bound $d$, operators
$\mathrm{Op}$, a final check $T$, a challenge map $\psi$ from coin blocks to $F$ and a prover $P$
from lists of coin blocks to polynomials: from the blocks $bs$ revealed so far and a claim $c$, on
no remaining block accept iff $c = T_{|bs|}(\psi(bs))$; on remaining blocks $b :: rest$, with
$g = P(bs)$, accept iff $\deg g \le d$, $c = \mathrm{Op}_{|bs|}(\psi(bs), g)$ and the run
accepts from $bs \mathbin{+\!\!+} [b]$ with claim $g(\psi(b))$ on $rest$. Here $\psi(bs)$ is
$\psi$ applied to each block. -/
noncomputable def verifyRaw (d : ℕ) (Op : ℕ → List F → F[X] → F) (T : ℕ → List F → F)
    (ψ : List Bool → F) (P : List (List Bool) → F[X]) :
    List (List Bool) → F → List (List Bool) → Bool
  | bs, c, [] => decide (c = T bs.length (bs.map ψ))
  | bs, c, b :: rest =>
      (decide ((P bs).natDegree ≤ d) && decide (c = Op bs.length (bs.map ψ) (P bs))) &&
        verifyRaw d Op T ψ P (bs ++ [b]) ((P bs).eval (ψ b)) rest

variable {d : ℕ} {Op : ℕ → List F → F[X] → F} {T : ℕ → List F → F} {ψ : List Bool → F}

/-- **The two runs agree.** If a prover $P'$ of challenges and a prover $P$ of coin blocks give
the same answer after each prefix of the remaining blocks $bs'$, then the sum-check run against
$P'$ on the challenges of $bs'$ from the challenges of $bs$ equals the run against $P$ on $bs'$
from $bs$. -/
theorem verify_eq_verifyRaw (P' : List F → F[X]) (P : List (List Bool) → F[X]) :
    ∀ (bs' bs : List (List Bool)) (c : F),
      (∀ i < bs'.length, P' ((bs ++ bs'.take i).map ψ) = P (bs ++ bs'.take i)) →
      verify d Op T P' (bs.map ψ) c (bs'.map ψ) = verifyRaw d Op T ψ P bs c bs'
  | [], bs, c, _ => by
    simp only [List.map_nil, verify_nil, List.length_map, verifyRaw]
  | b :: rest, bs, c, h => by
    have h0 : P' (bs.map ψ) = P bs := by
      simpa using h 0 (by simp)
    have ih := verify_eq_verifyRaw P' P rest (bs ++ [b]) ((P bs).eval (ψ b)) (fun i hi => by
      have := h (i + 1) (by simp only [List.length_cons]; omega)
      simpa [List.take_succ_cons, List.append_assoc] using this)
    rw [List.map_append, List.map_singleton] at ih
    rw [List.map_cons, verify_cons, h0, ih, List.length_map]
    rfl

end Raw

section Soundness

variable {F : Type*} [CommRing F] [IsDomain F] [Finite F] [DecidableEq F]
  {d k : ℕ} {Op : ℕ → List F → F[X] → F} {T : ℕ → List F → F} {H : ℕ → List F → F[X]}

/-- **Soundness against a prover of coin blocks.** Suppose the honest polynomials $H$ satisfy the
sum-check honesty conditions for $k$ rounds, degree bound $d$, operators $\mathrm{Op}$ and final
check $T$, and every fibre $\{u \in \{0,1\}^B \mid \psi(u) = a\}$ of the challenge map has at
most $M$ elements. From
blocks $bs$ with $|bs| + m = k$ and a false claim $c \ne T_{|bs|}(\psi(bs))$, every prover $P$
of coin blocks is accepted on at most $m \cdot d \cdot M \cdot 2^{n - B}$ of the coin strings of
length $n = m B + e$, the run reading the first $m$ blocks of $B$ coins. -/
theorem card_verifyRaw_le (hH : IsHonest k d Op T H) (P : List (List Bool) → F[X]) {B M : ℕ}
    {ψ : List Bool → F}
    (hM : ∀ a : F, (Finset.univ.filter fun u : Fin B → Bool => ψ (List.ofFn u) = a).card ≤ M) :
    ∀ (m n e : ℕ) (bs : List (List Bool)) (c : F), n = m * B + e → bs.length + m = k →
      c ≠ T bs.length (bs.map ψ) →
      (Finset.univ.filter fun f : Fin n → Bool =>
          verifyRaw d Op T ψ P bs c (readBlocks B id m (List.ofFn f)) = true).card ≤
        m * d * M * 2 ^ (n - B) := by
  have : Fintype F := Fintype.ofFinite F
  intro m
  induction m with
  | zero =>
    intro n e bs c _ _ hc
    simp [verifyRaw, hc]
  | succ m ih =>
    intro n e bs c hn hk hc
    obtain rfl : n = B + (m * B + e) := by rw [hn]; ring
    have hlt : bs.length < k := by omega
    have hlen : (bs.map ψ).length = bs.length := List.length_map _
    rw [card_filter_ofFn_append B (m * B + e)
      (fun l => verifyRaw d Op T ψ P bs c (readBlocks B id (m + 1) l) = true)]
    have hstep : ∀ (u : Fin B → Bool) (v : Fin (m * B + e) → Bool),
        readBlocks B id (m + 1) (List.ofFn u ++ List.ofFn v) =
          List.ofFn u :: readBlocks B id m (List.ofFn v) := fun u v =>
      readBlocks_succ_append B id m _ _ List.length_ofFn
    simp only [hstep]
    by_cases hcond : (P bs).natDegree ≤ d ∧ c = Op bs.length (bs.map ψ) (P bs)
    · obtain ⟨hdeg, hc'⟩ := hcond
      have hne : P bs ≠ H bs.length (bs.map ψ) := by
        intro he
        apply hc
        rw [hc', he, hH.op_eq bs.length hlt (bs.map ψ) hlen]
      have hv : ∀ (b : List Bool) (L : List (List Bool)),
          verifyRaw d Op T ψ P bs c (b :: L) =
            verifyRaw d Op T ψ P (bs ++ [b]) ((P bs).eval (ψ b)) L := by
        intro b L
        simp [verifyRaw, hdeg, hc']
      simp only [hv]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : Fin B → Bool =>
        (P bs).eval (ψ (List.ofFn u)) = (H bs.length (bs.map ψ)).eval (ψ (List.ofFn u)))]
      -- the challenges at which the two polynomials agree
      have hS := card_filter_eval_eq_le hne hdeg
        (hH.natDegree_le bs.length hlt (bs.map ψ) hlen)
      have hB1 : (Finset.univ.filter fun u : Fin B → Bool =>
          (P bs).eval (ψ (List.ofFn u)) =
            (H bs.length (bs.map ψ)).eval (ψ (List.ofFn u))).card ≤ d * M := by
        calc _ = ∑ a ∈ Finset.univ.filter
                  (fun a : F => (P bs).eval a = (H bs.length (bs.map ψ)).eval a),
                ((Finset.univ.filter fun u : Fin B → Bool =>
                  (P bs).eval (ψ (List.ofFn u)) =
                    (H bs.length (bs.map ψ)).eval (ψ (List.ofFn u))).filter
                    fun u => ψ (List.ofFn u) = a).card :=
              Finset.card_eq_sum_card_fiberwise (fun u hu => by
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
                  at hu ⊢
                exact hu)
          _ ≤ ∑ _a ∈ Finset.univ.filter
                  (fun a : F => (P bs).eval a = (H bs.length (bs.map ψ)).eval a), M := by
              refine Finset.sum_le_sum fun a _ => le_trans (Finset.card_le_card ?_) (hM a)
              intro u hu
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
              exact hu.2
          _ = (Finset.univ.filter
                (fun a : F => (P bs).eval a = (H bs.length (bs.map ψ)).eval a)).card * M := by
              rw [Finset.sum_const, smul_eq_mul]
          _ ≤ d * M := Nat.mul_le_mul_right _ hS
      have h1 := Finset.sum_le_card_nsmul (Finset.univ.filter fun u : Fin B → Bool =>
          (P bs).eval (ψ (List.ofFn u)) = (H bs.length (bs.map ψ)).eval (ψ (List.ofFn u)))
        (fun u => (Finset.univ.filter fun v : Fin (m * B + e) → Bool =>
          verifyRaw d Op T ψ P (bs ++ [List.ofFn u]) ((P bs).eval (ψ (List.ofFn u)))
            (readBlocks B id m (List.ofFn v)) = true).card)
        (2 ^ (m * B + e)) (fun u _ => (Finset.card_filter_le _ _).trans (by simp))
      have h2 := Finset.sum_le_card_nsmul (Finset.univ.filter fun u : Fin B → Bool =>
          ¬ (P bs).eval (ψ (List.ofFn u)) = (H bs.length (bs.map ψ)).eval (ψ (List.ofFn u)))
        (fun u => (Finset.univ.filter fun v : Fin (m * B + e) → Bool =>
          verifyRaw d Op T ψ P (bs ++ [List.ofFn u]) ((P bs).eval (ψ (List.ofFn u)))
            (readBlocks B id m (List.ofFn v)) = true).card)
        (m * d * M * 2 ^ (m * B + e - B)) (fun u hu => by
          rw [Finset.mem_filter] at hu
          refine ih (m * B + e) e (bs ++ [List.ofFn u]) _ rfl (by simp; omega) ?_
          rw [List.length_append, List.length_singleton, List.map_append, List.map_singleton,
            hH.eval_eq bs.length hlt (bs.map ψ) _ hlen]
          exact hu.2)
      have hC : (Finset.univ.filter fun u : Fin B → Bool =>
          ¬ (P bs).eval (ψ (List.ofFn u)) =
            (H bs.length (bs.map ψ)).eval (ψ (List.ofFn u))).card ≤ 2 ^ B :=
        (Finset.card_filter_le _ _).trans (by simp)
      rw [smul_eq_mul] at h1 h2
      have hpow : 2 ^ B * (m * d * M * 2 ^ (m * B + e - B)) ≤ m * d * M * 2 ^ (m * B + e) := by
        rcases Nat.eq_zero_or_pos m with hm | hm
        · subst hm
          simp
        · have hle : B ≤ m * B + e := by nlinarith
          have hpow' : 2 ^ B * 2 ^ (m * B + e - B) = 2 ^ (m * B + e) := by
            rw [← pow_add, Nat.add_sub_cancel' hle]
          calc 2 ^ B * (m * d * M * 2 ^ (m * B + e - B))
              = m * d * M * (2 ^ B * 2 ^ (m * B + e - B)) := by ring
            _ = m * d * M * 2 ^ (m * B + e) := by rw [hpow']
            _ ≤ m * d * M * 2 ^ (m * B + e) := le_rfl
      calc _ ≤ _ := add_le_add h1 h2
        _ ≤ d * M * 2 ^ (m * B + e) + 2 ^ B * (m * d * M * 2 ^ (m * B + e - B)) :=
          add_le_add (Nat.mul_le_mul_right _ hB1) (Nat.mul_le_mul_right _ hC)
        _ ≤ d * M * 2 ^ (m * B + e) + m * d * M * 2 ^ (m * B + e) := add_le_add le_rfl hpow
        _ = (m + 1) * d * M * 2 ^ (B + (m * B + e) - B) := by
          rw [Nat.add_sub_cancel_left]
          ring
    · have hfalse : ∀ (b : List Bool) (L : List (List Bool)),
          verifyRaw d Op T ψ P bs c (b :: L) = false := by
        intro b L
        simp only [verifyRaw]
        by_cases h1 : (P bs).natDegree ≤ d
        · have h2 : ¬c = Op bs.length (bs.map ψ) (P bs) := fun h2 => hcond ⟨h1, h2⟩
          simp [h1, h2]
        · simp [h1]
      simp only [hfalse]
      simp

end Soundness

end Cslib.Complexity.InteractiveProofs.PublicCoin
