/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.ImmermanVardi.Arith

/-!
# Immerman-Vardi: blocks of quantifiers and arithmetic on tuples of vertices

Helpers for writing the run of a machine as one positive least fixed point.

* `extend v w`: the assignment that extends the variables `v` by a block `w` of fresh variables,
  in the order in which `IsDef.exists` adds them; `oldPos` and `newPos` are the positions of the
  old and of the new variables. `isDef_exists_block` and `isDefR_exists_block` quantify a whole
  block.
* `tupleVal_lt`, `exists_tupleVal`: a `d`-tuple of vertices of an `n`-vertex graph stands for
  exactly the numbers below `n ^ d`.
* `pack t x e`: a tuple of length `2 d + 1` made of two `d`-tuples and one vertex, the shape of the
  arguments of the run relation, with `isDefR_atomC` reading the run relation at a constant last
  argument.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi.Tableau

variable {α β : Type*}

/-! ### Blocks of fresh variables -/

/-- **Extension of an assignment by a block of variables.** For $v : \{0, \dots, k - 1\} \to A$ and
$w : \{0, \dots, d - 1\} \to A$, the extension is the map on $\{0, \dots, k + d - 1\}$ that sends
$i < d$ to $w_{d - 1 - i}$ and $d + j$ to $v_j$: the last entry of $w$ comes first, as when the
entries of $w$ are bound one after the other by existential quantifiers. -/
def extend {k : ℕ} : {d : ℕ} → (Fin k → α) → (Fin d → α) → Fin (k + d) → α
  | 0, v, _ => v
  | d + 1, v, w => Fin.cons (w (Fin.last d)) (extend v (Fin.init w))

/-- **Positions of the old variables.** For $j < k$ and $d \in \mathbb{N}$, the position of the old
variable $j$ among $k + d$ variables after a block of $d$ fresh variables is $d + j$. -/
def oldPos {k : ℕ} : {d : ℕ} → Fin k → Fin (k + d)
  | 0, j => j
  | d + 1, j => (oldPos (d := d) j).succ

/-- **Positions of the fresh variables.** For $i < d$ and $k \in \mathbb{N}$, the position of the
fresh variable $i$ of a block of $d$ variables among $k + d$ variables is $d - 1 - i$. -/
def newPos {k : ℕ} : {d : ℕ} → Fin d → Fin (k + d)
  | 0, i => i.elim0
  | d + 1, i => Fin.lastCases 0 (fun i' => (newPos (k := k) (d := d) i').succ) i

private theorem extend_oldPos {k : ℕ} : ∀ {d : ℕ} (v : Fin k → α) (w : Fin d → α) (j : Fin k),
    extend v w (oldPos j) = v j
  | 0, _, _, _ => rfl
  | d + 1, v, w, j => by
    simp only [extend, oldPos, Fin.cons_succ]
    exact extend_oldPos v (Fin.init w) j

private theorem extend_newPos {k : ℕ} : ∀ {d : ℕ} (v : Fin k → α) (w : Fin d → α) (i : Fin d),
    extend v w (newPos i) = w i
  | 0, _, _, i => i.elim0
  | d + 1, v, w, i => by
    induction i using Fin.lastCases with
    | last => simp [extend, newPos]
    | cast i =>
      simp only [extend, newPos, Fin.lastCases_castSucc, Fin.cons_succ]
      exact extend_newPos v (Fin.init w) i

@[simp]
theorem extend_comp_oldPos {k d e : ℕ} (v : Fin k → α) (w : Fin d → α) (σ : Fin e → Fin k) :
    extend v w ∘ (oldPos ∘ σ) = v ∘ σ :=
  funext fun i => extend_oldPos v w (σ i)

@[simp]
theorem extend_comp_newPos {k d : ℕ} (v : Fin k → α) (w : Fin d → α) : extend v w ∘ newPos = w :=
  funext fun i => extend_newPos v w i

theorem isDef_exists_block {k : ℕ} : ∀ {d : ℕ} {P : Query (k + d)}, IsDef (k + d) P →
    IsDef k fun G v => ∃ w : Fin d → Fin G.1, P G (extend v w)
  | 0, P, hP => hP.congr fun G _ v => ⟨fun h => ⟨Fin.elim0, h⟩, fun ⟨_, h⟩ => h⟩
  | d + 1, P, hP => by
    have h := isDef_exists_block (d := d) (IsDef.exists (k := k + d) hP)
    refine h.congr fun G _ v => ⟨fun ⟨w, a, hw⟩ => ⟨Fin.snoc w a, ?_⟩,
      fun ⟨w, hw⟩ => ⟨Fin.init w, w (Fin.last d), hw⟩⟩
    simpa only [extend, Fin.init_snoc, Fin.snoc_last] using hw

theorem isDefR_exists_block {m k : ℕ} : ∀ {d : ℕ} {B : RQuery m (k + d)}, IsDefR m (k + d) B →
    IsDefR m k fun G X v => ∃ w : Fin d → Fin G.1, B G X (extend v w)
  | 0, B, hB => hB.congr fun G _ X v => ⟨fun h => ⟨Fin.elim0, h⟩, fun ⟨_, h⟩ => h⟩
  | d + 1, B, hB => by
    have h := isDefR_exists_block (d := d) (IsDefR.exists (k := k + d) hB)
    refine h.congr fun G _ X v => ⟨fun ⟨w, a, hw⟩ => ⟨Fin.snoc w a, ?_⟩,
      fun ⟨w, hw⟩ => ⟨Fin.init w, w (Fin.last d), hw⟩⟩
    simpa only [extend, Fin.init_snoc, Fin.snoc_last] using hw

/-! ### Tuples of vertices as numbers -/

private theorem tupleVal_succ {n d : ℕ} (w : Fin (d + 1) → Fin n) :
    tupleVal w = (w 0 : ℕ) + n * tupleVal (Fin.tail w) := by
  simp only [tupleVal, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ,
    pow_succ, Fin.tail, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem tupleVal_lt {n : ℕ} : ∀ {d : ℕ} (w : Fin d → Fin n), tupleVal w < n ^ d
  | 0, w => by simp [tupleVal]
  | d + 1, w => by
    rw [tupleVal_succ, pow_succ]
    have h1 := tupleVal_lt (Fin.tail w)
    have h2 := (w 0).2
    nlinarith

theorem exists_tupleVal {n : ℕ} : ∀ {d m : ℕ}, m < n ^ d → ∃ w : Fin d → Fin n, tupleVal w = m
  | 0, m, h => ⟨Fin.elim0, by
    simp only [pow_zero] at h
    simp only [tupleVal, Finset.univ_eq_empty, Finset.sum_empty]
    omega⟩
  | d + 1, m, h => by
    have hn : 0 < n := Nat.pos_of_ne_zero fun hn => by simp [hn] at h
    have hq : m / n < n ^ d := by
      rw [Nat.div_lt_iff_lt_mul hn]
      rwa [← pow_succ]
    obtain ⟨w', hw'⟩ := exists_tupleVal hq
    refine ⟨Fin.cons ⟨m % n, Nat.mod_lt _ hn⟩ w', ?_⟩
    rw [tupleVal_succ]
    simp only [Fin.cons_zero, Fin.tail_cons, hw']
    exact Nat.mod_add_div m n

/-! ### Comparisons and offsets of tuple values -/

variable {k d : ℕ}

theorem isDef_tv_le_const (σ : Fin d → Fin k) (c : ℕ) :
    IsDef k fun _ v => tupleVal (v ∘ σ) ≤ c := by
  refine (isDef_list_or (List.range (c + 1)) fun c' _ => isDef_tupleVal_eq_const σ c').congr ?_
  intro G _ v
  simp only [List.mem_range]
  exact ⟨fun ⟨c', hc', h⟩ => by omega, fun h => ⟨_, by omega, rfl⟩⟩

theorem isDef_tv_add_lt (σ τ : Fin d → Fin k) (c : ℕ) :
    IsDef k fun _ v => tupleVal (v ∘ σ) + c < tupleVal (v ∘ τ) := by
  have h := isDef_exists_block (d := d)
    ((isDef_tupleVal_add_const (oldPos ∘ σ) newPos c).and (isDef_tupleVal_lt newPos (oldPos ∘ τ)))
  refine h.congr fun G _ v => ?_
  simp only [extend_comp_oldPos, extend_comp_newPos]
  refine ⟨fun ⟨w, h1, h2⟩ => h1 ▸ h2, fun h => ?_⟩
  obtain ⟨w, hw⟩ := exists_tupleVal (lt_trans h (tupleVal_lt (v ∘ τ)))
  exact ⟨w, hw.symm, hw ▸ h⟩

theorem isDef_tv_sub_add (σ τ : Fin d → Fin k) (c j : ℕ) :
    IsDef k fun _ v => tupleVal (v ∘ σ) - c + j = tupleVal (v ∘ τ) := by
  have h := (isDef_exists_block (d := d)
    ((isDef_tupleVal_add_const newPos (oldPos ∘ σ) c).and
      (isDef_tupleVal_add_const newPos (oldPos ∘ τ) j))).or
    ((isDef_tv_le_const σ c).and (isDef_tupleVal_eq_const τ j))
  refine h.congr fun G _ v => ?_
  simp only [extend_comp_oldPos, extend_comp_newPos]
  constructor
  · rintro (⟨w, h1, h2⟩ | ⟨h1, h2⟩) <;> omega
  · intro h
    by_cases hc : c ≤ tupleVal (v ∘ σ)
    · obtain ⟨w, hw⟩ := exists_tupleVal
        (lt_of_le_of_lt (Nat.sub_le _ c) (tupleVal_lt (v ∘ σ)))
      exact Or.inl ⟨w, by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩

/-! ### Arguments of the run relation -/

/-- **Packing two tuples and a vertex.** For $t, x : \{0, \dots, d - 1\} \to A$ and $e \in A$, the
packed tuple of length $2d + 1$ has entries $t_0, \dots, t_{d-1}, x_0, \dots, x_{d-1}, e$. -/
def pack (t x : Fin d → α) (e : α) : Fin (d + d + 1) → α := fun i =>
  if h : (i : ℕ) < d then t ⟨i, h⟩
  else if h' : (i : ℕ) < d + d then x ⟨i - d, by omega⟩ else e

/-- **Position of an entry of the first tuple.** The position of entry $i < d$ of the first tuple
in a packed tuple of length $2d + 1$ is $i$. -/
def posT (i : Fin d) : Fin (d + d + 1) := ⟨i, by omega⟩

/-- **Position of an entry of the second tuple.** The position of entry $i < d$ of the second
tuple in a packed tuple of length $2d + 1$ is $d + i$. -/
def posX (i : Fin d) : Fin (d + d + 1) := ⟨d + i, by omega⟩

/-- **Position of the last vertex.** The position of the last vertex in a packed tuple of length
$2d + 1$ is $2d$. -/
def posE : Fin (d + d + 1) := ⟨d + d, by omega⟩

@[simp]
private theorem pack_posT (t x : Fin d → α) (e : α) (i : Fin d) : pack t x e (posT i) = t i := by
  simp [pack, posT]

@[simp]
private theorem pack_posX (t x : Fin d → α) (e : α) (i : Fin d) : pack t x e (posX i) = x i := by
  simp [pack, posX]

@[simp]
theorem pack_posE (t x : Fin d → α) (e : α) : pack t x e posE = e := by
  simp [pack, posE]

@[simp]
theorem pack_comp_posT (t x : Fin d → α) (e : α) : pack t x e ∘ posT = t :=
  funext fun i => pack_posT t x e i

@[simp]
theorem pack_comp_posX (t x : Fin d → α) (e : α) : pack t x e ∘ posX = x :=
  funext fun i => pack_posX t x e i

theorem comp_pack (g : α → β) (t x : Fin d → α) (e : α) :
    g ∘ pack t x e = pack (g ∘ t) (g ∘ x) (g e) := by
  funext i
  simp only [Function.comp, pack]
  split_ifs <;> rfl

theorem pack_eta (w : Fin (d + d + 1) → α) : pack (w ∘ posT) (w ∘ posX) (w posE) = w := by
  funext i
  simp only [pack, Function.comp, posT, posX, posE]
  split_ifs with h1 h2
  · rfl
  · exact congrArg w (Fin.ext (by simp only; omega))
  · exact congrArg w (Fin.ext (by simp only; omega))

theorem isDefR_atomC (σ τ : Fin d → Fin k) (c : ℕ) :
    IsDefR (d + d + 1) k fun G X v => ∃ e : Fin G.1, (e : ℕ) = c ∧ X (pack (v ∘ σ) (v ∘ τ) e) := by
  have h := IsDefR.exists ((IsDefR.lift (m := d + d + 1) (isDef_val_eq_const 0 c)).and
    (IsDefR.atom (pack (Fin.succ ∘ σ) (Fin.succ ∘ τ) 0)))
  refine h.congr fun G _ X v => ?_
  simp only [comp_pack, ← Function.comp_assoc, Fin.cons_comp_succ, Fin.cons_zero]

end MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi.Tableau
