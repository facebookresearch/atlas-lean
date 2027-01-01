/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.InteractiveProofs.QBFArithmetization
public import CSLibExt.Complexity.InteractiveProofs.SumCheck
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Ring

/-!
# Shamir's protocol for TQBF over a ring

Shamir's interactive proof for a quantified CNF formula with prefix `Q` and matrix `φ`, as an
instance of the operator-by-operator protocol of `CSLibExt.Complexity.InteractiveProofs.SumCheck`
with the operator sequence `ops = shamirOps Q`.

* The state of the protocol is the list `rs` of challenges drawn so far. The point it determines,
  `point ops rs`, starts at the all-zero point and sets the variable of operator `i` to the `i`-th
  challenge (`point_snoc`).
* `shamirOp ops i rs g` is `ops[i].reduce (x v) (g.eval 1) (g.eval 0)` at the current point `x`
  and the variable `v` of operator `i`; `shamirTruth ops f i rs` is stage `i` of `f` at the
  current point; `shamirHonest Q φ i rs` is, for distinct variables of `Q` and `i < ops.length`, the
  restriction of stage `i + 1` to the line through the current point in the variable of operator
  `i`, and zero otherwise.
* `isHonest_shamir`: when the variables of `Q` are distinct, these data satisfy `IsHonest` with
  `|ops|` rounds and degree bound `max 2 (numLits φ)`.
* `shamirTruth_zero_nil`: the initial true claim is the indicator of `EvalQBF Q φ` at the
  all-false assignment.
* `card_verify_readBlocks_le`: soundness when every challenge is read off a block of `B` coin bits
  through a map `ψ` whose fibres have at most `M` elements; the verifier then accepts from a false
  claim on at most `m * d * M * 2 ^ (n - B)` of the `2 ^ n` coin strings of length `n = m * B + e`.
  This is the per-round form of the bound, so a sampling bias costs a constant factor in total
  when `M * |F| / 2 ^ B` is bounded.

Sources: A. Shamir, "IP = PSPACE", J. ACM 39 (1992), 869-877; C. Lund, L. Fortnow, H. Karloff and
N. Nisan, "Algebraic methods for interactive proof systems", J. ACM 39 (1992), 859-868; S. Arora
and B. Barak, Computational Complexity: A Modern Approach, Cambridge University Press, 2009,
Section 8.3.
-/

@[expose] public section

open Polynomial

namespace Cslib.Complexity.TQBFProtocol

open Cslib.Complexity.QBFArithmetization Cslib.Complexity.SumCheck
open Cslib.Logic.LegacyPL MetaMathlibExt.Complexity.KeyTheorems.TQBFPSPACEComplete

section Point

variable {F : Type*}

/-- **Point after challenges, from a start point.** For operators $O_1, O_2, \dots$, challenges
$r_1, r_2, \dots$ and a start point $x$: `pointAux (O₁ :: os) (r₁ :: rs) x` is
`pointAux os rs (x[var O₁ ↦ r₁])`, and the result is $x$ when either list is empty. -/
def pointAux : List ArithOp → List F → (ℕ → F) → ℕ → F
  | [], _, x => x
  | _ :: _, [], x => x
  | o :: os, r :: rs, x => pointAux os rs (Function.update x o.var r)

/-- **Point after challenges.** `point ops rs` is `pointAux ops rs 0`: starting from the all-zero
point, the variable of the $i$-th operator is set to the $i$-th challenge, in order. -/
def point [Zero F] (ops : List ArithOp) (rs : List F) : ℕ → F := pointAux ops rs 0

@[simp]
theorem pointAux_nil_right (ops : List ArithOp) (x : ℕ → F) : pointAux ops [] x = x := by
  cases ops <;> rfl

@[simp]
theorem point_nil [Zero F] (ops : List ArithOp) : point ops ([] : List F) = 0 :=
  pointAux_nil_right ops 0

theorem pointAux_snoc : ∀ (ops : List ArithOp) (rs : List F) (x : ℕ → F) (r : F)
    (h : rs.length < ops.length),
    pointAux ops (rs ++ [r]) x = Function.update (pointAux ops rs x) ops[rs.length].var r
  | [], _, _, _, h => absurd h (Nat.not_lt_zero _)
  | o :: os, [], x, r, _ => by
    have e1 : pointAux (o :: os) ([] ++ [r]) x = pointAux os [] (Function.update x o.var r) :=
      rfl
    rw [e1, pointAux_nil_right, pointAux_nil_right]
    rfl
  | o :: os, r' :: rs, x, r, h => by
    have h' : rs.length < os.length := by simpa using h
    have e1 : pointAux (o :: os) ((r' :: rs) ++ [r]) x =
        pointAux os (rs ++ [r]) (Function.update x o.var r') := rfl
    have e2 : pointAux (o :: os) (r' :: rs) x = pointAux os rs (Function.update x o.var r') :=
      rfl
    rw [e1, e2, pointAux_snoc os rs _ r h']
    simp

/-- Appending a challenge sets the variable of the next operator to it. -/
theorem point_snoc [Zero F] (ops : List ArithOp) (rs : List F) (r : F)
    (h : rs.length < ops.length) :
    point ops (rs ++ [r]) = Function.update (point ops rs) ops[rs.length].var r :=
  pointAux_snoc ops rs 0 r h

end Point

section Shamir

variable {F : Type*} [CommRing F]

/-- **Shamir's consistency operator.** In round $i$ at state $rs$, with $O$ the $i$-th operator
(`ops.getD i (lin 0)`), $v$ its variable and $x$ = `point ops rs`, the operator sends a
polynomial $g$ to `O.reduce (x v) (g.eval 1) (g.eval 0)`. -/
def shamirOp (ops : List ArithOp) (i : ℕ) (rs : List F) (g : F[X]) : F :=
  (ops.getD i (.lin 0)).reduce (point ops rs (ops.getD i (.lin 0)).var) (g.eval 1) (g.eval 0)

/-- **Shamir's truth function.** In round $i$ at state $rs$ the true claim is stage $i$ of $f$
at the current point: `stage ops f i (point ops rs)`. -/
def shamirTruth (ops : List ArithOp) (f : (ℕ → F) → F) (i : ℕ) (rs : List F) : F :=
  stage ops f i (point ops rs)

/-- **Shamir's honest polynomials.** When the variables of $Q$ are distinct and
$i < |\mathrm{shamirOps}\ Q|$, the honest polynomial of round $i$ at state $rs$ is a polynomial
$p$ of degree at most `max 2 (numLits φ)` with
$p(t) = \mathrm{stage}_{i+1}(x[v \mapsto t])$ for all $t$, where $x$ is the current point and $v$
the variable of operator $i$ (chosen by `exists_restriction_shamirOps`); otherwise it is $0$. -/
noncomputable def shamirHonest (Q : List (Bool × ℕ)) (φ : CNF) (i : ℕ) (rs : List F) : F[X] :=
  if h : (Q.map Prod.snd).Nodup ∧ i < (shamirOps Q).length then
    Classical.choose (exists_restriction_shamirOps h.1 φ i h.2 (point (shamirOps Q) rs))
  else 0

theorem shamirHonest_spec {Q : List (Bool × ℕ)} (hQ : (Q.map Prod.snd).Nodup) (φ : CNF) {i : ℕ}
    (hi : i < (shamirOps Q).length) (rs : List F) :
    (shamirHonest Q φ i rs).natDegree ≤ max 2 (numLits φ) ∧
      ∀ t : F, stage (shamirOps Q) (cnfPoly φ) (i + 1)
        (Function.update (point (shamirOps Q) rs) (shamirOps Q)[i].var t) =
          (shamirHonest Q φ i rs).eval t := by
  have h : (Q.map Prod.snd).Nodup ∧ i < (shamirOps Q).length := ⟨hQ, hi⟩
  rw [shamirHonest]
  split_ifs
  exact Classical.choose_spec (exists_restriction_shamirOps h.1 φ i h.2 _)

/-- **Honesty of Shamir's protocol.** When the variables of the prefix are distinct, Shamir's
operators, truth function and honest polynomials satisfy `IsHonest` with `|shamirOps Q|` rounds
and degree bound `max 2 (numLits φ)`. -/
theorem isHonest_shamir {Q : List (Bool × ℕ)} (hQ : (Q.map Prod.snd).Nodup) (φ : CNF) :
    IsHonest (shamirOps Q).length (max 2 (numLits φ)) (shamirOp (shamirOps Q))
      (shamirTruth (shamirOps Q) (cnfPoly φ)) (shamirHonest (F := F) Q φ) where
  natDegree_le i hi rs _ := (shamirHonest_spec hQ φ hi rs).1
  op_eq i hi rs _ := by
    have hspec := (shamirHonest_spec (F := F) hQ φ hi rs).2
    rw [shamirTruth, shamirOp, List.getD_eq_getElem _ _ hi, stage_eq_apply _ _ _ hi]
    exact ArithOp.apply_eq_reduce_eval _ _ _ _ hspec
  eval_eq i hi rs r hrs := by
    have hspec := (shamirHonest_spec (F := F) hQ φ hi rs).2
    subst hrs
    rw [shamirTruth, point_snoc _ _ _ hi]
    exact hspec r

open Classical in
/-- The initial true claim is the indicator of the quantified formula at the all-false
assignment. -/
theorem shamirTruth_zero_nil (Q : List (Bool × ℕ)) (φ : CNF) :
    shamirTruth (shamirOps Q) (cnfPoly φ) 0 ([] : List F) =
      if EvalQBF Q φ (fun _ => false) then 1 else 0 := by
  rw [shamirTruth, point_nil, stage_zero]
  have h0 : (0 : ℕ → F) = boolPoint (fun _ => false) := by
    rw [boolPoint_false]
    rfl
  rw [h0, applyOps_shamirOps_boolPoint]

/-- The final true claim is the arithmetized formula at the current point. -/
theorem shamirTruth_length (ops : List ArithOp) (f : (ℕ → F) → F) (rs : List F) :
    shamirTruth ops f ops.length rs = f (point ops rs) := by
  rw [shamirTruth, stage_length]

end Shamir

section Blocks

variable {F : Type*}

/-- **Challenges read from blocks of bits.** `readBlocks B ψ m l` reads $m$ consecutive blocks of
$B$ bits from $l$ and applies $\psi$ to each: it is `[]` for $m = 0$ and
`ψ (l.take B) :: readBlocks B ψ (m - 1) (l.drop B)` otherwise. -/
def readBlocks (B : ℕ) (ψ : List Bool → F) : ℕ → List Bool → List F
  | 0, _ => []
  | m + 1, l => ψ (l.take B) :: readBlocks B ψ m (l.drop B)

@[simp]
theorem readBlocks_zero (B : ℕ) (ψ : List Bool → F) (l : List Bool) : readBlocks B ψ 0 l = [] :=
  rfl

theorem readBlocks_succ_append (B : ℕ) (ψ : List Bool → F) (m : ℕ) (u v : List Bool)
    (hu : u.length = B) : readBlocks B ψ (m + 1) (u ++ v) = ψ u :: readBlocks B ψ m v := by
  rw [readBlocks, List.take_left' hu, List.drop_left' hu]

@[simp]
theorem length_readBlocks (B : ℕ) (ψ : List Bool → F) : ∀ (m : ℕ) (l : List Bool),
    (readBlocks B ψ m l).length = m
  | 0, _ => rfl
  | m + 1, l => by rw [readBlocks, List.length_cons, length_readBlocks B ψ m]

/-- Counting bit vectors of length `B + n` by their first `B` bits. -/
private theorem card_filter_ofFn_append (B n : ℕ) (p : List Bool → Prop) [DecidablePred p] :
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

variable [CommRing F] [IsDomain F] [Finite F] [DecidableEq F]
  {d k : ℕ} {Op : ℕ → List F → F[X] → F} {T : ℕ → List F → F} {H : ℕ → List F → F[X]}

/-- **Soundness with challenges read from coin blocks.** Suppose `IsHonest k d Op T H` and every
challenge is $\psi$ of a block of $B$ coin bits, where each fibre
$\{u \in \{0,1\}^B \mid \psi(u) = a\}$ has at most $M$ elements. From a state $rs$ with
$|rs| + m = k$ and a false claim $c \ne T_{|rs|}(rs)$, every prover $P$ is accepted on at most
$m \cdot d \cdot M \cdot 2^{n - B}$ of the coin strings of length $n = m B + e$. -/
theorem card_verify_readBlocks_le (hH : IsHonest k d Op T H) (P : List F → F[X]) {B M : ℕ}
    {ψ : List Bool → F}
    (hM : ∀ a : F, (Finset.univ.filter fun u : Fin B → Bool => ψ (List.ofFn u) = a).card ≤ M) :
    ∀ (m n e : ℕ) (rs : List F) (c : F), n = m * B + e → rs.length + m = k →
      c ≠ T rs.length rs →
      (Finset.univ.filter fun f : Fin n → Bool =>
          verify d Op T P rs c (readBlocks B ψ m (List.ofFn f)) = true).card ≤
        m * d * M * 2 ^ (n - B) := by
  have : Fintype F := Fintype.ofFinite F
  intro m
  induction m with
  | zero =>
    intro n e rs c _ _ hc
    simp [hc]
  | succ m ih =>
    intro n e rs c hn hk hc
    obtain rfl : n = B + (m * B + e) := by rw [hn]; ring
    have hlt : rs.length < k := by omega
    rw [card_filter_ofFn_append B (m * B + e)
      (fun l => verify d Op T P rs c (readBlocks B ψ (m + 1) l) = true)]
    have hstep : ∀ (u : Fin B → Bool) (v : Fin (m * B + e) → Bool),
        readBlocks B ψ (m + 1) (List.ofFn u ++ List.ofFn v) =
          ψ (List.ofFn u) :: readBlocks B ψ m (List.ofFn v) := fun u v =>
      readBlocks_succ_append B ψ m _ _ (List.length_ofFn)
    simp only [hstep]
    by_cases hcond : (P rs).natDegree ≤ d ∧ c = Op rs.length rs (P rs)
    · obtain ⟨hdeg, hc'⟩ := hcond
      have hne : P rs ≠ H rs.length rs := by
        intro he
        apply hc
        rw [hc', he, hH.op_eq rs.length hlt rs rfl]
      have hv : ∀ (r : F) (L : List F),
          verify d Op T P rs c (r :: L) = verify d Op T P (rs ++ [r]) ((P rs).eval r) L := by
        intro r L
        simp [hdeg, hc']
      simp only [hv]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : Fin B → Bool =>
        (P rs).eval (ψ (List.ofFn u)) = (H rs.length rs).eval (ψ (List.ofFn u)))]
      -- the challenges at which the two polynomials agree
      have hS := card_filter_eval_eq_le hne hdeg (hH.natDegree_le rs.length hlt rs rfl)
      have hB1 : (Finset.univ.filter fun u : Fin B → Bool =>
          (P rs).eval (ψ (List.ofFn u)) = (H rs.length rs).eval (ψ (List.ofFn u))).card ≤
            d * M := by
        calc _ = ∑ a ∈ Finset.univ.filter (fun a : F => (P rs).eval a = (H rs.length rs).eval a),
                ((Finset.univ.filter fun u : Fin B → Bool =>
                  (P rs).eval (ψ (List.ofFn u)) = (H rs.length rs).eval (ψ (List.ofFn u))).filter
                    fun u => ψ (List.ofFn u) = a).card :=
              Finset.card_eq_sum_card_fiberwise (fun u hu => by
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
                  at hu ⊢
                exact hu)
          _ ≤ ∑ _a ∈ Finset.univ.filter (fun a : F => (P rs).eval a = (H rs.length rs).eval a),
                M := by
              refine Finset.sum_le_sum fun a _ => le_trans (Finset.card_le_card ?_) (hM a)
              intro u hu
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
              exact hu.2
          _ = (Finset.univ.filter
                (fun a : F => (P rs).eval a = (H rs.length rs).eval a)).card * M := by
              rw [Finset.sum_const, smul_eq_mul]
          _ ≤ d * M := Nat.mul_le_mul_right _ hS
      have h1 := Finset.sum_le_card_nsmul (Finset.univ.filter fun u : Fin B → Bool =>
          (P rs).eval (ψ (List.ofFn u)) = (H rs.length rs).eval (ψ (List.ofFn u)))
        (fun u => (Finset.univ.filter fun v : Fin (m * B + e) → Bool =>
          verify d Op T P (rs ++ [ψ (List.ofFn u)]) ((P rs).eval (ψ (List.ofFn u)))
            (readBlocks B ψ m (List.ofFn v)) = true).card)
        (2 ^ (m * B + e)) (fun u _ => (Finset.card_filter_le _ _).trans (by simp))
      have h2 := Finset.sum_le_card_nsmul (Finset.univ.filter fun u : Fin B → Bool =>
          ¬ (P rs).eval (ψ (List.ofFn u)) = (H rs.length rs).eval (ψ (List.ofFn u)))
        (fun u => (Finset.univ.filter fun v : Fin (m * B + e) → Bool =>
          verify d Op T P (rs ++ [ψ (List.ofFn u)]) ((P rs).eval (ψ (List.ofFn u)))
            (readBlocks B ψ m (List.ofFn v)) = true).card)
        (m * d * M * 2 ^ (m * B + e - B)) (fun u hu => by
          rw [Finset.mem_filter] at hu
          refine ih (m * B + e) e (rs ++ [ψ (List.ofFn u)]) _ rfl (by simp; omega) ?_
          rw [List.length_append, List.length_singleton,
            hH.eval_eq rs.length hlt rs _ rfl]
          exact hu.2)
      have hC : (Finset.univ.filter fun u : Fin B → Bool =>
          ¬ (P rs).eval (ψ (List.ofFn u)) = (H rs.length rs).eval (ψ (List.ofFn u))).card ≤
            2 ^ B :=
        (Finset.card_filter_le _ _).trans (by simp)
      rw [smul_eq_mul] at h1 h2
      have hpow : 2 ^ B * (m * d * M * 2 ^ (m * B + e - B)) ≤ m * d * M * 2 ^ (m * B + e) := by
        rcases Nat.eq_zero_or_pos m with hm | hm
        · subst hm; simp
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
    · have hfalse : ∀ (r : F) (L : List F), verify d Op T P rs c (r :: L) = false := by
        intro r L
        rw [verify_cons]
        by_cases h1 : (P rs).natDegree ≤ d
        · have h2 : ¬c = Op rs.length rs (P rs) := fun h2 => hcond ⟨h1, h2⟩
          simp [h1, h2]
        · simp [h1]
      simp only [hfalse]
      simp

end Blocks

end Cslib.Complexity.TQBFProtocol
