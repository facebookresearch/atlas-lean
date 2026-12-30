/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Sion

@[expose] public section

open Matrix Convexity

/-! # Von Neumann's minimax theorem for finite matrix games

For a payoff matrix `A : Matrix (Fin m) (Fin n) ℝ`, a mixed strategy of the
row player is a point `p` of `Convexity.StdSimplex ℝ (Fin m)` and a mixed
strategy of the column player is a point `q` of `Convexity.StdSimplex ℝ (Fin n)`.
The expected payoff is `p.weights ⬝ᵥ (A *ᵥ q.weights)`; the row player maximizes
and the column player minimizes. `matrixGame_minimax` states that the value of
the game exists:
maximizing first or minimizing first gives the same value, attained at a
saddle point (`matrixGame_exists_isSaddlePointOn`). The saddle point exists for finite nonempty
sets of pure strategies of any type (`matrixGame_exists_isSaddlePointOn_of_fintype`).

Both results specialize Mathlib's `Sion.exists_isSaddlePointOn`, whose
module docstring leaves this finite matrix-game case as a TODO. This file
covers roadmap package ML-16 of the Atlas TCS canon roadmap.

Source: J. von Neumann, "Zur Theorie der Gesellschaftsspiele",
Math. Annalen 100 (1928), 295--320; M. Sion, "On general minimax theorems",
Pacific J. Math. 8 (1958), 171--176.
-/

-- The mixed strategies on a finite type, as a set of vectors, are convex.
private theorem convex_range_weights {ι : Type*} [Finite ι] :
    Convex ℝ (Set.range fun t : StdSimplex ℝ ι => ⇑t.weights) := by
  have := Fintype.ofFinite ι
  rw [StdSimplex.range_toFun_comp_weights]
  refine (convex_iInter fun i => convex_halfSpace_ge (LinearMap.proj i).isLinear 0).inter ?_
  exact convex_hyperplane (f := fun s : ι → ℝ => ∑ i, s i)
    ⟨fun s t => Finset.sum_add_distrib, fun c s => (Finset.mul_sum _ _ _).symm⟩ 1

-- The mixed strategies on a finite type, as a set of vectors, are compact.
private theorem isCompact_range_weights {ι : Type*} [Finite ι] :
    IsCompact (Set.range fun t : StdSimplex ℝ ι => ⇑t.weights) :=
  isCompact_range (StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).continuous

/-- The payoff as a linear function of the column strategy. -/
private noncomputable def matrixGameRight {M N : Type*} [Fintype M] [Fintype N]
    (A : Matrix M N ℝ) (p : M → ℝ) : (N → ℝ) →ₗ[ℝ] ℝ where
  toFun q := p ⬝ᵥ (A *ᵥ q)
  map_add' x y := by simp [mulVec_add, dotProduct_add]
  map_smul' c x := by simp [mulVec_smul, dotProduct_smul]

/-- The payoff as a linear function of the row strategy. -/
private noncomputable def matrixGameLeft {M N : Type*} [Fintype M] [Fintype N]
    (A : Matrix M N ℝ) (q : N → ℝ) : (M → ℝ) →ₗ[ℝ] ℝ where
  toFun p := p ⬝ᵥ (A *ᵥ q)
  map_add' x y := by simp [add_dotProduct]
  map_smul' c x := by simp [smul_dotProduct]

private theorem matrixGame_continuous_left {M N : Type*} [Fintype M] [Fintype N]
    (A : Matrix M N ℝ) (q : N → ℝ) : Continuous fun p : M → ℝ => p ⬝ᵥ (A *ᵥ q) := by
  unfold dotProduct; fun_prop

private theorem matrixGame_continuous_right {M N : Type*} [Fintype M] [Fintype N]
    (A : Matrix M N ℝ) (p : M → ℝ) : Continuous fun q : N → ℝ => p ⬝ᵥ (A *ᵥ q) := by
  simp only [dotProduct, mulVec]; fun_prop

/-- **Every matrix game with finite nonempty sets of pure strategies has a saddle point in mixed
strategies.** Let $M$ and $N$ be finite nonempty sets and $A$ a real $M \times N$ matrix. There are
probability vectors $p$ indexed by $M$ and $q$ indexed by $N$ such that $p'^{\top} A q \le p^{\top}
A q \le p^{\top} A q'$ for all probability vectors $p'$ indexed by $M$ and $q'$ indexed by $N$.

Source: the minimax theorem for matrix games, J. von Neumann, *Zur Theorie der Gesellschaftsspiele*,
Mathematische Annalen 100, 1928 (not read; unverified). -/
theorem matrixGame_exists_isSaddlePointOn_of_fintype {M N : Type*} [Fintype M] [Fintype N]
    [Nonempty M] [Nonempty N] (A : Matrix M N ℝ) :
    ∃ (p : StdSimplex ℝ M) (q : StdSimplex ℝ N),
      (∀ p' : StdSimplex ℝ M,
        p'.weights ⬝ᵥ (A *ᵥ q.weights) ≤ p.weights ⬝ᵥ (A *ᵥ q.weights)) ∧
      ∀ q' : StdSimplex ℝ N,
        p.weights ⬝ᵥ (A *ᵥ q.weights) ≤ p.weights ⬝ᵥ (A *ᵥ q'.weights) := by
  obtain ⟨i₀⟩ := ‹Nonempty M›
  obtain ⟨j₀⟩ := ‹Nonempty N›
  obtain ⟨_, ⟨q, rfl⟩, _, ⟨p, rfl⟩, h⟩ :=
    Sion.exists_isSaddlePointOn (f := fun q p => p ⬝ᵥ (A *ᵥ q))
      (Set.range_nonempty_iff_nonempty.2 ⟨StdSimplex.single j₀⟩) convex_range_weights
      isCompact_range_weights
      (fun p _ => (matrixGame_continuous_right A p).continuousOn.lowerSemicontinuousOn)
      (fun p _ => ((matrixGameRight A p).convexOn convex_range_weights).quasiconvexOn)
      convex_range_weights (Set.range_nonempty_iff_nonempty.2 ⟨StdSimplex.single i₀⟩)
      isCompact_range_weights
      (fun q _ => (matrixGame_continuous_left A q).continuousOn.upperSemicontinuousOn)
      (fun q _ => ((matrixGameLeft A q).concaveOn convex_range_weights).quasiconcaveOn)
  exact ⟨p, q, fun p' => h _ ⟨q, rfl⟩ _ ⟨p', rfl⟩, fun q' => h _ ⟨q', rfl⟩ _ ⟨p, rfl⟩⟩

/-- A finite matrix game has a saddle point: mixed strategies `p` and `q`
such that `p` is a best response to `q` and `q` is a best response to `p`. -/
theorem matrixGame_exists_isSaddlePointOn {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (p : StdSimplex ℝ (Fin m)) (q : StdSimplex ℝ (Fin n)),
      (∀ p' : StdSimplex ℝ (Fin m),
        p'.weights ⬝ᵥ (A *ᵥ q.weights) ≤ p.weights ⬝ᵥ (A *ᵥ q.weights)) ∧
      ∀ q' : StdSimplex ℝ (Fin n),
        p.weights ⬝ᵥ (A *ᵥ q.weights) ≤ p.weights ⬝ᵥ (A *ᵥ q'.weights) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact matrixGame_exists_isSaddlePointOn_of_fintype A

/-- For finite `ι` and continuous `f`, `t ↦ f t.weights` has compact range on `StdSimplex ℝ ι`. -/
private theorem isCompact_range_comp_weights {ι : Type*} [Finite ι] {f : (ι → ℝ) → ℝ}
    (hf : Continuous f) : IsCompact (Set.range fun t : StdSimplex ℝ ι => f t.weights) :=
  isCompact_range (hf.comp (StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).continuous)

private theorem matrixGame_bddBelow {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin m → ℝ) :
    BddBelow (Set.range fun q : StdSimplex ℝ (Fin n) =>
      p ⬝ᵥ (A *ᵥ q.weights)) :=
  (isCompact_range_comp_weights (matrixGame_continuous_right A p)).bddBelow

private theorem matrixGame_bddAbove {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (q : Fin n → ℝ) :
    BddAbove (Set.range fun p : StdSimplex ℝ (Fin m) =>
      p.weights ⬝ᵥ (A *ᵥ q)) :=
  (isCompact_range_comp_weights (matrixGame_continuous_left A q)).bddAbove

/-- **Von Neumann's minimax theorem.** For a finite matrix game with at
least one row and one column, the row player's maximin value equals the
column player's minimax value. -/
theorem matrixGame_minimax {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    (⨆ p : StdSimplex ℝ (Fin m), ⨅ q : StdSimplex ℝ (Fin n),
      p.weights ⬝ᵥ (A *ᵥ q.weights)) =
      ⨅ q : StdSimplex ℝ (Fin n), ⨆ p : StdSimplex ℝ (Fin m),
        p.weights ⬝ᵥ (A *ᵥ q.weights) := by
  obtain ⟨p₀, q₀, hp, hq⟩ := matrixGame_exists_isSaddlePointOn hm hn A
  have : Nonempty (StdSimplex ℝ (Fin m)) := ⟨p₀⟩
  have : Nonempty (StdSimplex ℝ (Fin n)) := ⟨q₀⟩
  have hinf (p : StdSimplex ℝ (Fin m)) :
      ⨅ q : StdSimplex ℝ (Fin n), p.weights ⬝ᵥ (A *ᵥ q.weights) ≤
        p₀.weights ⬝ᵥ (A *ᵥ q₀.weights) :=
    (ciInf_le (matrixGame_bddBelow A p.weights) q₀).trans (hp p)
  have hsup (q : StdSimplex ℝ (Fin n)) :
      p₀.weights ⬝ᵥ (A *ᵥ q₀.weights) ≤
        ⨆ p : StdSimplex ℝ (Fin m), p.weights ⬝ᵥ (A *ᵥ q.weights) :=
    (hq q).trans (le_ciSup (matrixGame_bddAbove A q.weights) p₀)
  refine le_antisymm ((ciSup_le hinf).trans (le_ciInf hsup)) ?_
  calc (⨅ q : StdSimplex ℝ (Fin n), ⨆ p : StdSimplex ℝ (Fin m),
          p.weights ⬝ᵥ (A *ᵥ q.weights))
      ≤ ⨆ p : StdSimplex ℝ (Fin m), p.weights ⬝ᵥ (A *ᵥ q₀.weights) :=
        ciInf_le ⟨_, Set.forall_mem_range.2 hsup⟩ q₀
    _ ≤ p₀.weights ⬝ᵥ (A *ᵥ q₀.weights) := ciSup_le hp
    _ ≤ ⨅ q : StdSimplex ℝ (Fin n), p₀.weights ⬝ᵥ (A *ᵥ q.weights) :=
        le_ciInf hq
    _ ≤ ⨆ p : StdSimplex ℝ (Fin m), ⨅ q : StdSimplex ℝ (Fin n),
          p.weights ⬝ᵥ (A *ᵥ q.weights) :=
        le_ciSup ⟨_, Set.forall_mem_range.2 hinf⟩ p₀

private theorem loss_map_equiv {I J I' J' : Type*} [Fintype I] [Fintype J]
    [Fintype I'] [Fintype J'] (e : I ≃ I') (f : J ≃ J') (M : Matrix I' J' ℝ)
    (p : StdSimplex ℝ I) (q : StdSimplex ℝ J) :
    (p.map e).weights ⬝ᵥ (M *ᵥ (q.map f).weights) =
      p.weights ⬝ᵥ ((fun i j => M (e i) (f j) : Matrix I J ℝ) *ᵥ q.weights) := by
  let A : Matrix I J ℝ := fun i j => M (e i) (f j)
  change (p.map e).weights ⬝ᵥ (M *ᵥ (q.map f).weights) = p.weights ⬝ᵥ (A *ᵥ q.weights)
  rw [dot_mulVec_eq_sum_sum _ M, dot_mulVec_eq_sum_sum _ A]
  symm
  refine Fintype.sum_equiv f _ _ fun j => Fintype.sum_equiv e _ _ fun i => ?_
  simp only [StdSimplex.weights_map, Finsupp.mapDomain_apply_of_injective e.injective,
    Finsupp.mapDomain_apply_of_injective f.injective, A]

-- The public `Fin`-indexed saddle point, reindexed, with signs reversed for losses.
theorem exists_loss_saddle {I J : Type*} [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] (M : Matrix I J ℝ) :
    ∃ (p : StdSimplex ℝ I) (q : StdSimplex ℝ J),
      (∀ y : StdSimplex ℝ J, p.weights ⬝ᵥ (M *ᵥ y.weights) ≤ p.weights ⬝ᵥ (M *ᵥ q.weights)) ∧
      ∀ x : StdSimplex ℝ I, p.weights ⬝ᵥ (M *ᵥ q.weights) ≤ x.weights ⬝ᵥ (M *ᵥ q.weights) := by
  let e := Fintype.equivFin I
  let f := Fintype.equivFin J
  let A : Matrix (Fin (Fintype.card I)) (Fin (Fintype.card J)) ℝ :=
    fun i j => M (e.symm i) (f.symm j)
  obtain ⟨p, q, hp, hq⟩ := matrixGame_exists_isSaddlePointOn
    Fintype.card_pos Fintype.card_pos (-A)
  have heval (x : StdSimplex ℝ (Fin (Fintype.card I)))
      (y : StdSimplex ℝ (Fin (Fintype.card J))) :
      (x.map e.symm).weights ⬝ᵥ (M *ᵥ (y.map f.symm).weights) =
        x.weights ⬝ᵥ (A *ᵥ y.weights) :=
    loss_map_equiv e.symm f.symm M x y
  refine ⟨p.map e.symm, q.map f.symm, fun y => ?_, fun x => ?_⟩
  · have hy : (y.map f).map f.symm = y := by
      rw [StdSimplex.map_map, show (fun j => f.symm (f j)) = id from funext f.symm_apply_apply,
        StdSimplex.map_id]
    have h := hq (y.map f)
    simpa only [neg_mulVec, dotProduct_neg, neg_le_neg_iff, ← heval, hy] using h
  · have hx : (x.map e).map e.symm = x := by
      rw [StdSimplex.map_map, show (fun i => e.symm (e i)) = id from funext e.symm_apply_apply,
        StdSimplex.map_id]
    have h := hp (x.map e)
    simpa only [neg_mulVec, dotProduct_neg, neg_le_neg_iff, ← heval, hx] using h
