/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.RelativeIntervalRealization.Cells

/-!
# Gluing prism cells along repeated cut times

The two copies of a vertex give consecutive faces of the cell.
Equal consecutive cumulative coordinates make the faces agree at
the given point. A longer interval of equal coordinates follows by induction.
-/

open CategoryTheory SimplexCategory Convexity Topology
open scoped Simplicial unitInterval

noncomputable section

namespace SSet.IntervalRealization

variable {n m l : ℕ} {T : Type*} [TopologicalSpace T]

/-- Functoriality of pushforward along ordinal maps, by `StdSimplex.map_comp`. -/
public lemma map_comp (x : Point n) (f : ⦋n⦌ ⟶ ⦋m⦌) (g : ⦋m⦌ ⟶ ⦋l⦌) :
    (x.map f).map g = x.map (f ≫ g) :=
  (StdSimplex.map_comp x f g).symm

/-- The earlier face has the cut just before `k`, by `δ_comp_toMk₁_of_lt`. -/
public lemma lower_cut (k : Fin (n + 1)) :
    SimplexCategory.δ k.castSucc ≫ toMk₁ (cut k) = toMk₁ k.castSucc := by
  rw [δ_comp_toMk₁_of_lt _ _ k.castSucc.castSucc_lt_succ, Fin.pred_succ]

/-- The later face has the cut just after `k`, by `δ_comp_toMk₁_of_le`. -/
public lemma upper_cut (k : Fin (n + 1)) :
    SimplexCategory.δ k.succ ≫ toMk₁ (cut k) = toMk₁ k.succ := by
  rw [cut, ← Fin.castSucc_succ, δ_comp_toMk₁_of_le _ _ le_rfl, Fin.castPred_castSucc]

private lemma face_project {k : Fin (n + 1)} (x : Point n) (j : Fin (n + 2))
    (hs : SimplexCategory.δ j ≫ SimplexCategory.σ k = 𝟙 _)
    (hc : SimplexCategory.δ j ≫ toMk₁ (cut k) = toMk₁ j) :
    (x.map (SimplexCategory.δ j)).map (SimplexCategory.σ k) = x ∧
      (time k (x.map (SimplexCategory.δ j)) : ℝ) = before x j := by
  constructor
  · rw [map_comp, hs]
    exact StdSimplex.map_id x
  · change ((x.map (SimplexCategory.δ j)).map (toMk₁ (cut k))).weights 0 = _
    rw [map_comp, hc]
    rfl

/-- A continuous map on each cell and values at all intermediate cuts.
The two distinguished faces of the cell at `k` give the values at `k` and `k+1`. -/
public structure CellMaps (n : ℕ) (T : Type*) [TopologicalSpace T] where
  /-- Values at cuts, including the two endpoints. -/
  edge : Fin (n + 2) → Point n → T
  /-- The map on the simplex duplicating `k`. -/
  cell : Fin (n + 1) → C(Point (n + 1), T)
  /-- Before the duplicated vertex. -/
  lower : ∀ k x, cell k (x.map (SimplexCategory.δ k.castSucc)) = edge k.castSucc x
  /-- After the duplicated vertex. -/
  upper : ∀ k x, cell k (x.map (SimplexCategory.δ k.succ)) = edge k.succ x

namespace CellMaps

variable (F : CellMaps n T)

private lemma ties (x : Point n) (i j : Fin (n + 2)) (h : i ≤ j)
    (e : before x i = before x j) : F.edge i x = F.edge j x := by
  induction j using Fin.induction with
  | zero => rw [le_antisymm h (Fin.zero_le _)]
  | succ j ih =>
    rcases h.eq_or_lt with rfl | h
    · rfl
    have hij : i ≤ j.castSucc := by
      simp only [Fin.le_def, Fin.lt_def, Fin.val_succ, Fin.val_castSucc] at h ⊢
      omega
    have he := le_antisymm (before_mono x hij)
      ((before_mono x j.castSucc_lt_succ.le).trans_eq e.symm)
    rw [ih hij he, ← F.lower, ← F.upper]
    apply congrArg (F.cell j)
    obtain ⟨a, b⟩ := face_project x _ δ_comp_σ_self (lower_cut j)
    obtain ⟨c, d⟩ := face_project x _ δ_comp_σ_succ (upper_cut j)
    exact cell_injective j (a.trans c.symm) (Subtype.ext (b.trans (he.symm.trans (e.trans d.symm))))

private lemma ordered {k l : Fin (n + 1)} (h : k < l) (p q : Point (n + 1))
    (hx : p.map (SimplexCategory.σ k) = q.map (SimplexCategory.σ l))
    (ht : time k p = time l q) : F.cell k p = F.cell l q := by
  let x := p.map (SimplexCategory.σ k)
  have a : (time k p : ℝ) ≤ before x k.succ := (time_bounds k p).2
  have b : before x l.castSucc ≤ (time k p : ℝ) := by
    dsimp [x]
    rw [hx, ht]
    exact (time_bounds l q).1
  have hkl := Fin.succ_le_castSucc_iff.mpr h
  have c := before_mono x hkl
  have d := le_antisymm a (c.trans b)
  have e := le_antisymm c (b.trans a)
  obtain ⟨kp, kt⟩ := face_project x _ δ_comp_σ_succ (upper_cut k)
  obtain ⟨lp, lt⟩ := face_project x _ δ_comp_σ_self (lower_cut l)
  have eqp := cell_injective k kp (Subtype.ext (kt.trans d.symm))
  have eqq := cell_injective l (lp.trans hx)
    ((Subtype.ext (lt.trans (e.symm.trans d.symm))).trans ht)
  exact (congrArg (F.cell k) eqp.symm).trans ((F.upper k x).trans
    ((F.ties x _ _ hkl e).trans ((F.lower l x).symm.trans (congrArg (F.cell l) eqq))))

private def family : C((Σ _ : Fin (n + 1), Point (n + 1)), T) where
  toFun a := F.cell a.1 a.2
  continuous_toFun := continuous_sigma fun k ↦ (F.cell k).continuous

private lemma agree (a b : Σ _ : Fin (n + 1), Point (n + 1))
    (e : project n a = project n b) : F.family a = F.family b := by
  obtain ⟨k, p⟩ := a
  obtain ⟨l, q⟩ := b
  have hx := congrArg Prod.fst e
  have ht := congrArg Prod.snd e
  rcases lt_trichotomy k l with h | rfl | h
  · exact F.ordered h p q hx ht
  · obtain rfl : p = q := cell_injective k hx ht
    rfl
  · exact (F.ordered h q p hx.symm ht.symm).symm

/-- The continuous prism map obtained by gluing the given cells. -/
public def glue : C(Point n × I, T) := (project_quotient n).lift F.family F.agree

/-- The glued map restricts to the original map on every prism cell. -/
public lemma glue_project (k : Fin (n + 1)) (p : Point (n + 1)) :
    F.glue (p.map (SimplexCategory.σ k), time k p) = F.cell k p :=
  ContinuousMap.congr_fun ((project_quotient n).lift_comp F.family F.agree) ⟨k, p⟩

/-- A cut of cumulative mass `t` gives the prescribed value at time `t`. -/
public lemma glue_at (x : Point n) (j : Fin (n + 2)) (t : I) (h : before x j = t) :
    F.glue (x, t) = F.edge j x := by
  induction j using Fin.cases with
  | zero =>
    obtain ⟨a, b⟩ := face_project x _ δ_comp_σ_self (lower_cut (0 : Fin (n + 1)))
    have p := F.glue_project 0 (x.map (SimplexCategory.δ (0 : Fin (n + 1)).castSucc))
    rw [a, show time _ _ = t from Subtype.ext (b.trans h), F.lower] at p
    exact p
  | succ k =>
    obtain ⟨a, b⟩ := face_project x _ δ_comp_σ_succ (upper_cut k)
    have p := F.glue_project k (x.map (SimplexCategory.δ k.succ))
    rw [a, show time _ _ = t from Subtype.ext (b.trans h), F.upper] at p
    exact p

end CellMaps
end SSet.IntervalRealization
