/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic

/-!
# A self-similar line of tiles

Tiles are indexed by `ℕ`; each tile has two ends, `false` and `true`, and ends of tiles are joined
in pairs by connectors carrying one of four labels. Eight consecutive tiles form a block, and the
connectors between the blocks follow the same rule as the connectors between the tiles, so that the
line of tiles is self-similar.

The group `Conn` of order eight acts on the ends of the tiles: the element `u` crosses the
connectors of label `l` for which `chi l u = true`. The labels `1`, `2`, `3` correspond to the three
nonzero characters of a group of order four.

## Main definitions

* `Matching`: a partial matching with labelled edges, and `Matching.cross`, the action of `Conn` on
  it.
* `innerEdge`: the connectors inside a block of eight tiles.
* `lineEdge`: the connectors of the line of tiles.
* `diag`, `blockIso`, `connPerm`, `innerPerm`: permutations of tiles of any size.

## Main results

* `blockIso_connPerm`: a connector permutation is the product of the connector permutation of the
  next level and of the connectors inside the blocks.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.SimpleIntermediateGrowth

open Equiv

/-- The connector group: triples of bits, multiplied by `mulConn`. -/
abbrev Conn : Type := Bool × Bool × Bool

/-- The product of two elements of the connector group, bitwise exclusive or. -/
def mulConn (u v : Conn) : Conn := (xor u.1 v.1, xor u.2.1 v.2.1, xor u.2.2 v.2.2)

/- The four characters of the connector group which are used as labels. The characters `1`, `2`,
`3` factor through a quotient of order four and are its three nonzero characters. -/
/-- The Boolean character of the connector group associated with a label. -/
def chi : Fin 4 → Conn → Bool
  | 0, u => u.1
  | 1, u => u.2.1
  | 2, u => u.2.2
  | 3, u => xor u.2.1 u.2.2

private lemma chi_mulConn (l : Fin 4) (u v : Conn) :
    chi l (mulConn u v) = xor (chi l u) (chi l v) := by
  revert l u v; decide

/-! ### Labelled matchings -/

/-- A partial matching of `X` whose edges carry labels in `Fin 4`. -/
structure Matching (X : Type*) where
  /-- The label of the edge at `x` and its other endpoint. -/
  edge : X → Option (Fin 4 × X)
  /-- The matching is symmetric. -/
  symm : ∀ {x l y}, edge x = some (l, y) → edge y = some (l, x)

namespace Matching

variable {X : Type*} (m : Matching X)

/-- The action at `x` crosses its edge if one exists and `u` selects its label. -/
def crossFun (u : Conn) (x : X) : X :=
  match m.edge x with
  | some (l, y) => if chi l u then y else x
  | none => x

/-- At an edge labelled `l`, `crossFun` goes to the other endpoint if `chi l u` and stays if not. -/
lemma crossFun_of_some {u : Conn} {x y : X} {l : Fin 4} (h : m.edge x = some (l, y)) :
    m.crossFun u x = if chi l u then y else x := by
  simp [crossFun, h]

/-- The map `crossFun` fixes every unmatched point. -/
lemma crossFun_of_none {u : Conn} {x : X} (h : m.edge x = none) : m.crossFun u x = x := by
  simp [crossFun, h]

private lemma crossFun_crossFun (u v : Conn) (x : X) :
    m.crossFun u (m.crossFun v x) = m.crossFun (mulConn u v) x := by
  rcases h : m.edge x with _ | ⟨l, y⟩
  · simp [m.crossFun_of_none h]
  · have h' := m.symm h
    rw [m.crossFun_of_some h, m.crossFun_of_some h, chi_mulConn]
    by_cases hv : chi l v <;> by_cases hu : chi l u <;>
      simp [hu, hv, m.crossFun_of_some h, m.crossFun_of_some h']

/-- Applying `crossFun` twice with the same connector element returns the starting point. -/
lemma crossFun_self (u : Conn) (x : X) : m.crossFun u (m.crossFun u x) = x := by
  rw [crossFun_crossFun]
  have h0 : mulConn u u = (false, false, false) := by revert u; decide
  rcases h : m.edge x with _ | ⟨l, y⟩
  · simp [m.crossFun_of_none h]
  · have h1 : ∀ l, chi l (false, false, false) = false := by decide
    rw [m.crossFun_of_some h, h0, h1]; simp

/-- The involution crossing all edges whose label is seen by `u`. -/
def cross (u : Conn) : Perm X where
  toFun := m.crossFun u
  invFun := m.crossFun u
  left_inv := m.crossFun_self u
  right_inv := m.crossFun_self u

private lemma cross_mul (u v : Conn) : m.cross u * m.cross v = m.cross (mulConn u v) := by
  ext x : 1; exact m.crossFun_crossFun u v x

end Matching

/-! ### The connectors -/

/- The connectors inside a block of eight tiles: `innerEdge p e` is the label of the connector at
the end `e` of the `p`-th tile, together with the tile and the end it leads to. There are two outer
ends, the end `false` of the tile `0` and the end `true` of the tile `7`. -/
/-- The label and destination of a tile end's connector within its block, if present. -/
def innerEdge : Fin 8 → Bool → Option (Fin 4 × Fin 8 × Bool)
  | 0, true => some (0, 1, false)
  | 1, false => some (0, 0, true)
  | 1, true => some (1, 2, true)
  | 2, true => some (1, 1, true)
  | 2, false => some (0, 3, false)
  | 3, false => some (0, 2, false)
  | 3, true => some (2, 4, true)
  | 4, true => some (2, 3, true)
  | 4, false => some (0, 5, false)
  | 5, false => some (0, 4, false)
  | 5, true => some (3, 6, true)
  | 6, true => some (3, 5, true)
  | 6, false => some (0, 7, false)
  | 7, false => some (0, 6, false)
  | 0, false => none
  | 7, true => none

/-- The tile of a block which contains its outer end `e`. -/
def outerTile : Bool → Fin 8
  | false => 0
  | true => 7

private lemma innerEdge_eq_none_iff (p : Fin 8) (e : Bool) :
    innerEdge p e = none ↔ p = outerTile e := by
  revert p e; decide

/-- Neither outer end of a block has an inner connector. -/
lemma innerEdge_outerTile (e : Bool) : innerEdge (outerTile e) e = none :=
  (innerEdge_eq_none_iff _ _).2 rfl

/-- The matching given by the connectors inside a block. -/
def innerMatching : Matching (Fin 8 × Bool) where
  edge x := innerEdge x.1 x.2
  symm {x l y} := by revert x l y; decide

/- The connectors of the line of tiles: `lineEdge i e` is the label of the connector at the end `e`
of the tile `i`, together with the tile and the end it leads to. The tiles `8 * q + p` with `p < 8`
form the block `q`; the connectors inside the blocks are given by `innerEdge`, and those between
blocks by `lineEdge` itself. Only the end `false` of the tile `0` has no connector. -/
/-- The label and destination of a tile end's connector on the line, if present. -/
def lineEdge (i : ℕ) (e : Bool) : Option (Fin 4 × ℕ × Bool) :=
  match innerEdge ⟨i % 8, Nat.mod_lt _ (by norm_num)⟩ e with
  | some (l, p, e') => some (l, 8 * (i / 8) + (p : ℕ), e')
  | none => if h : i = 0 then none else
      (lineEdge (i / 8) e).map fun x => (x.1, 8 * x.2.1 + (outerTile x.2.2 : ℕ), x.2.2)
termination_by i
decreasing_by omega

private lemma lineEdge_inner {q : ℕ} {p : Fin 8} {e : Bool} {l : Fin 4} {p' : Fin 8} {e' : Bool}
    (h : innerEdge p e = some (l, p', e')) :
    lineEdge (8 * q + (p : ℕ)) e = some (l, 8 * q + (p' : ℕ), e') := by
  have hp : (⟨(8 * q + p) % 8, Nat.mod_lt _ (by norm_num)⟩ : Fin 8) = p :=
    Fin.ext (by have := p.2; simp only []; omega)
  have hq : (8 * q + (p : ℕ)) / 8 = q := by have := p.2; omega
  rw [lineEdge, hp, h]
  simp [hq]

private lemma lineEdge_outer (q : ℕ) (e : Bool) :
    lineEdge (8 * q + (outerTile e : ℕ)) e =
      (lineEdge q e).map fun x : Fin 4 × ℕ × Bool =>
        (x.1, 8 * x.2.1 + (outerTile x.2.2 : ℕ), x.2.2) := by
  have hp : (⟨(8 * q + outerTile e) % 8, Nat.mod_lt _ (by norm_num)⟩ : Fin 8) = outerTile e :=
    Fin.ext (by have := (outerTile e).2; simp only []; omega)
  have hq : (8 * q + (outerTile e : ℕ)) / 8 = q := by have := (outerTile e).2; omega
  rw [lineEdge, hp, innerEdge_outerTile]
  simp only [hq]
  split_ifs with h
  · have hq0 : q = 0 := by omega
    subst hq0
    cases e
    · rw [lineEdge]; simp [innerEdge]
    · simp [outerTile] at h
  · rfl

/-- A line connector followed from its other end leads back, with the same label. -/
lemma lineEdge_symm {i : ℕ} {e : Bool} {l : Fin 4} {j : ℕ} {e' : Bool}
    (h : lineEdge i e = some (l, j, e')) : lineEdge j e' = some (l, i, e) := by
  induction i using Nat.strong_induction_on generalizing e l j e' with
  | _ i ih =>
    obtain ⟨q, p, rfl⟩ : ∃ (q : ℕ) (p : Fin 8), i = 8 * q + p :=
      ⟨i / 8, ⟨i % 8, Nat.mod_lt _ (by norm_num)⟩, by simp only []; omega⟩
    rcases hp : innerEdge p e with _ | ⟨l', p', e''⟩
    · obtain rfl := (innerEdge_eq_none_iff _ _).1 hp
      rw [lineEdge_outer] at h
      rcases hl : lineEdge q e with _ | ⟨l₀, j₀, baseEnds⟩
      · simp [hl] at h
      · rw [hl] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rcases Nat.eq_zero_or_pos q with rfl | hq
        · cases e
          · rw [lineEdge] at hl; simp [innerEdge] at hl
          · have := ih 0 (by simp [outerTile]) hl
            rw [lineEdge_outer, this]; rfl
        · have := ih q (by omega) hl
          rw [lineEdge_outer, this]; rfl
    · rw [lineEdge_inner hp] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact lineEdge_inner (innerMatching.symm (x := (p, e)) hp)

/-- The matching given by the connectors of the line of tiles. -/
def lineMatching : Matching (ℕ × Bool) where
  edge x := lineEdge x.1 x.2
  symm h := lineEdge_symm h

/-! ### Permutations of tiles -/

variable {W W' : Type*}

/-- A permutation of `W`, acting on all the tiles of `T × W` in the same way. -/
def diag (T : Type*) {W : Type*} : Perm W →* Perm (T × W) where
  toFun a := prodCongr (Equiv.refl T) a
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The diagonal action leaves the tile index unchanged and applies `a` within the tile. -/
@[simp] lemma diag_apply (T : Type*) (a : Perm W) (x : T × W) : diag T a x = (x.1, a x.2) := rfl

/-- The identification of the tiles `Fin 8 × W` of the next level with blocks of eight tiles. -/
def blockEquiv (W : Type*) : ℕ × (Fin 8 × W) ≃ ℕ × W where
  toFun x := (8 * x.1 + x.2.1, x.2.2)
  invFun y := (y.1 / 8, (⟨y.1 % 8, Nat.mod_lt _ (by norm_num)⟩, y.2))
  left_inv x := by
    obtain ⟨q, p, w⟩ := x
    have := p.2
    refine Prod.ext ?_ (Prod.ext (Fin.ext ?_) rfl) <;> simp only [] <;> omega
  right_inv y := Prod.ext (by simp only []; omega) rfl

/-- Tile `p` of block `q` is tile `8 * q + p` on the line, with the same internal coordinate. -/
lemma blockEquiv_apply (q : ℕ) (p : Fin 8) (w : W) :
    blockEquiv W (q, (p, w)) = (8 * q + p, w) := rfl

/-- The identification of permutations of the line of blocks with permutations of the line. -/
def blockIso (W : Type*) : Perm (ℕ × (Fin 8 × W)) ≃* Perm (ℕ × W) := (blockEquiv W).permCongrHom

/-- Acting after flattening the blocks agrees with flattening after the block action. -/
lemma blockIso_apply (σ : Perm (ℕ × (Fin 8 × W))) (x : ℕ × (Fin 8 × W)) :
    blockIso W σ (blockEquiv W x) = blockEquiv W (σ x) := by
  simp [blockIso, Equiv.permCongrHom]

/-- Acting diagonally within each block and across blocks gives the diagonal action on tiles. -/
lemma blockIso_diag_diag (a : Perm W) : blockIso W (diag ℕ (diag (Fin 8) a)) = diag ℕ a := by
  ext x : 1
  obtain ⟨x, rfl⟩ := (blockEquiv W).surjective x
  rw [blockIso_apply]; rfl

/-- The embedding of the ends of the tiles. -/
def endsEmb (T : Type*) (e : Bool ↪ W) : T × Bool ↪ T × W := (Function.Embedding.refl T).prodMap e

/-- The outer ends of a block. -/
def outerEnds (e : Bool ↪ W) : Bool ↪ Fin 8 × W := ⟨fun b => (outerTile b, e b), fun b c h => by
  simpa using congrArg Prod.snd h⟩

/-- The outer end `b` of a block is end `b` in tile `outerTile b`. -/
@[simp] lemma outerEnds_apply (e : Bool ↪ W) (b : Bool) : outerEnds e b = (outerTile b, e b) := rfl

namespace Matching

variable {T : Type*} (m : Matching (T × Bool)) (e : Bool ↪ W)

/-- The permutation that crosses the matching edges selected by `u` and fixes non-endpoints. -/
noncomputable def lift (u : Conn) : Perm (T × W) := (m.cross u).viaEmbedding (endsEmb T e)

/-- On a tile end, the lifted action agrees with `crossFun` on the end indices. -/
lemma lift_end (u : Conn) (t : T) (b : Bool) :
    m.lift e u (t, e b) = ((m.crossFun u (t, b)).1, e (m.crossFun u (t, b)).2) :=
  Perm.viaEmbedding_apply _ (endsEmb T e) (t, b)

/-- The lifted action fixes every point that is not a tile end. -/
lemma lift_of_notMem (u : Conn) (t : T) {w : W} (hw : ∀ b, w ≠ e b) :
    m.lift e u (t, w) = (t, w) :=
  Perm.viaEmbedding_apply_of_notMem _ _ _ fun ⟨x, hx⟩ => hw x.2 (congrArg Prod.snd hx).symm

/-- Multiplying lifted permutations corresponds to multiplying their connector elements. -/
lemma lift_mul (u v : Conn) : m.lift e u * m.lift e v = m.lift e (mulConn u v) := by
  rw [lift, lift, lift, ← m.cross_mul]
  exact ((Perm.viaEmbeddingHom (endsEmb T e)).map_mul _ _).symm

/-- Each lifted connector permutation is its own inverse. -/
lemma lift_inv (u : Conn) : (m.lift e u)⁻¹ = m.lift e u :=
  ((Perm.viaEmbeddingHom (endsEmb T e)).map_inv _).symm

/-- The all-false connector element acts as the identity. -/
lemma lift_one : m.lift e (false, false, false) = 1 := by
  have h := m.lift_mul e (false, false, false) (false, false, false)
  exact mul_eq_left.1 h

end Matching

/-- The action of `u` on the line of tiles: cross the connectors seen by `u`. -/
noncomputable abbrev connPerm (e : Bool ↪ W) (u : Conn) : Perm (ℕ × W) := lineMatching.lift e u

/-- The action of `u` on a block of tiles: cross the inner connectors seen by `u`. -/
noncomputable abbrev innerPerm (e : Bool ↪ W) (u : Conn) : Perm (Fin 8 × W) :=
  innerMatching.lift e u

/-- Inner connector permutations fix both outer ends of the block. -/
lemma innerPerm_outerTile (e : Bool ↪ W) (u : Conn) (b : Bool) :
    innerPerm e u (outerTile b, e b) = (outerTile b, e b) := by
  rw [innerPerm, innerMatching.lift_end,
    innerMatching.crossFun_of_none (x := (outerTile b, b)) (innerEdge_outerTile b)]

/-- Inner crossings followed by crossings between blocks give the connector action on the line. -/
theorem blockIso_connPerm (e : Bool ↪ W) (u : Conn) :
    blockIso W (connPerm (outerEnds e) u * diag ℕ (innerPerm e u)) = connPerm e u := by
  ext x : 1
  obtain ⟨⟨q, p, w⟩, rfl⟩ := (blockEquiv W).surjective x
  rw [blockIso_apply, Perm.mul_apply, diag_apply, blockEquiv_apply q p w]
  simp only []
  by_cases hw : ∃ b, w = e b
  · obtain ⟨b, rfl⟩ := hw
    rw [connPerm, connPerm, innerPerm, Matching.lift_end, Matching.lift_end]
    rcases hp : innerEdge p b with _ | ⟨l, p', b'⟩
    · obtain rfl := (innerEdge_eq_none_iff _ _).1 hp
      rw [innerMatching.crossFun_of_none (x := (outerTile b, b)) hp]
      have h1 := lineMatching.lift_end (outerEnds e) u q b
      rw [outerEnds_apply] at h1
      rw [h1]
      have h2 := lineEdge_outer q b
      rcases hq : lineEdge q b with _ | ⟨l, j, b'⟩
      · rw [hq] at h2
        rw [lineMatching.crossFun_of_none (x := (q, b)) hq,
          lineMatching.crossFun_of_none (x := (8 * q + (outerTile b : ℕ), b)) h2]
        rfl
      · rw [hq] at h2
        rw [lineMatching.crossFun_of_some (x := (q, b)) hq,
          lineMatching.crossFun_of_some (x := (8 * q + (outerTile b : ℕ), b)) h2]
        split_ifs <;> rfl
    · rw [innerMatching.crossFun_of_some (x := (p, b)) hp,
        lineMatching.crossFun_of_some (x := (8 * q + (p : ℕ), b)) (lineEdge_inner hp)]
      have key : ∀ (r : Fin 8) (c : Bool), innerEdge r c ≠ none →
          lineMatching.lift (outerEnds e) u (q, (r, e c)) = (q, (r, e c)) := by
        intro r c hr
        refine lineMatching.lift_of_notMem _ _ _ fun b₁ hb₁ => hr ?_
        have h1 : r = outerTile b₁ := congrArg Prod.fst hb₁
        have h2 : c = b₁ := e.injective (congrArg Prod.snd hb₁)
        subst h2; rw [h1]; exact innerEdge_outerTile _
      split_ifs
      · have h3 : innerEdge p' b' = some (l, p, b) := innerMatching.symm (x := (p, b)) hp
        rw [key _ _ (by rw [h3]; simp)]; rfl
      · rw [key _ _ (by rw [hp]; simp)]; rfl
  · push Not at hw
    rw [connPerm, connPerm, innerPerm, lineMatching.lift_of_notMem e u _ hw,
      innerMatching.lift_of_notMem e u _ hw, lineMatching.lift_of_notMem]
    · rfl
    · exact fun b hb => hw b (congrArg Prod.snd hb)

/-! ### Environments of tiles -/

/-- A tile environment records each end's connector label and opposite endpoint type, if any. -/
abbrev Env : Type := Bool → Option (Fin 4 × Bool)

/-- The environment of the tile `t` of the line of tiles. -/
def env (t : ℕ) : Env := fun b => (lineEdge t b).map fun x => (x.1, x.2.2)

/-- The environment of the `p`-th tile of a block with environment `η`. -/
def subEnv (η : Env) (p : Fin 8) : Env := fun b =>
  match innerEdge p b with
  | some (l, _, b') => some (l, b')
  | none => η b

/-- A tile's environment is the subenvironment at its position in its block. -/
lemma env_block (q : ℕ) (p : Fin 8) : env (8 * q + (p : ℕ)) = subEnv (env q) p := by
  funext b
  rcases hp : innerEdge p b with _ | ⟨l, p', b'⟩
  · obtain rfl := (innerEdge_eq_none_iff _ _).1 hp
    simp only [env, subEnv, lineEdge_outer, innerEdge_outerTile]
    cases lineEdge q b <;> rfl
  · simp only [env, subEnv, lineEdge_inner hp, hp, Option.map_some]

/-- The two ends of an environment satisfy the prescribed restrictions on labels and neighbours. -/
def IsValid (η : Env) : Prop :=
  (η false = none ∨ η false = some (0, true) ∨ η false = some (0, false)) ∧
  (η true = some (0, false) ∨ η true = some (1, true) ∨ η true = some (2, true) ∨
    η true = some (3, true))

/-- The validity of a tile environment is decidable. -/
instance instDecidableIsValid (η : Env) : Decidable (IsValid η) := by unfold IsValid; infer_instance

/-- Every tile on the line has a valid environment. -/
lemma isValid_env (t : ℕ) : IsValid (env t) := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    obtain ⟨q, p, rfl⟩ : ∃ (q : ℕ) (p : Fin 8), t = 8 * q + p :=
      ⟨t / 8, ⟨t % 8, Nat.mod_lt _ (by norm_num)⟩, by simp only []; omega⟩
    rw [env_block]
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · have h0 : env 0 = subEnv (fun _ => none) 0 := by
        funext b
        cases b
        · simp only [env, subEnv, innerEdge]; rw [lineEdge]; simp [innerEdge]
        · simp only [env, subEnv, innerEdge]; rw [lineEdge]; simp [innerEdge]
      rw [h0]
      clear ih
      revert p; decide
    · have := ih q (by omega)
      generalize env q = η at this
      revert this
      have h : ∀ x y : Option (Fin 4 × Bool), ∀ p : Fin 8,
          IsValid (fun b => bif b then y else x) →
            IsValid (subEnv (fun b => bif b then y else x) p) := by decide
      have h2 : η = fun b => bif b then η true else η false := by funext b; cases b <;> rfl
      rw [h2]; exact h _ _ _

end MathlibExt.GroupTheory.SimpleIntermediateGrowth
