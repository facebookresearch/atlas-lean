/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.AutFreeGroupPropertyT.Data
public import MathlibExt.GroupTheory.AutFreeGroupPropertyT.Words

/-!
# Double cosets of the signed permutations

A vector fixed by the signed permutations has an orbit map whose inner products only depend on the
double coset of a group element and of its inverse. The file reads the tables of points and signed
permutations and proves that a table entry names the double coset of the product it stands for.

## Main results

* `kk_of_ent`: a checked table entry computes an inner product of the orbit map.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.AutFreeGroupPropertyT

open NielsenGeneration

/-! ### Reading the tables -/

/-- The entry `i` of a list, counted from `0`, and `d` beyond its end. -/
def nth {α : Type} (d : α) (l : List α) : ℕ → α :=
  List.rec (fun _ => d) (fun a _ ih i => Nat.rec a (fun k _ => ih k) i) l

/-- The field `i` of `P`, for fields of `w` bits with the field `0` in the lowest bits. -/
def field (w P i : ℕ) : ℕ := Nat.mod (Nat.shiftRight P (Nat.mul w i)) (Nat.pow 2 w)

/-- The test whether `p i` is true for all numbers `i` below a bound. -/
def allB (p : ℕ → Bool) : ℕ → Bool := Nat.rec true fun k ih => Bool.rec false ih (p k)

/-- If the test `allB p N` succeeds, then `p i` is true for all `i < N`. -/
theorem allB_spec {p : ℕ → Bool} {N : ℕ} (h : allB p N = true) : ∀ i < N, p i = true := by
  induction N with
  | zero => simp
  | succ N ih =>
    obtain ⟨h1, h2⟩ := of_boolRec (a := p N) (b := allB p N) h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact ih h2 i hi
    · exact h1

private theorem mod_idem (i N : ℕ) : Nat.mod (Nat.mod i N) N = Nat.mod i N := Nat.mod_mod i N

private theorem of_allB_mod {p : ℕ → Bool} {N : ℕ} (hN : 0 < N) (h : allB p N = true)
    (hp : ∀ i, p (Nat.mod i N) = p i) (i : ℕ) : p i = true :=
  hp i ▸ allB_spec h _ (Nat.mod_lt i hN)

/-- The bound for the digits on which the point `i` acts: `6` for `i < 29`, `8` for `29 ≤ i < 76`
and `10` for `76 ≤ i`. -/
def bound (i : ℕ) : ℕ := Bool.rec (Bool.rec 6 8 (Nat.ble 29 i)) 10 (Nat.ble 76 i)

/-- The substitution that sends each digit `d < m` to the word in the field `d` of `16` bits of `P`
and fixes the digits from `m` on. -/
def sub16 (P m d : ℕ) : ℕ := Bool.rec (field 16 P d) d (Nat.ble m d)

/-- The substitution of the point `i`, with `i` read modulo `118`, the number of points. -/
def F (i : ℕ) : ℕ → ℕ := sub16 (nth 0 ptF (Nat.mod i 118)) (bound (Nat.mod i 118))

/-- The substitution of the inverse of the point `i`, with `i` read modulo `118`, the number of
points. -/
def B (i : ℕ) : ℕ → ℕ := sub16 (nth 0 ptB (Nat.mod i 118)) (bound (Nat.mod i 118))

/-- The inverse of a permutation `P` of the digits from `2` to `15`, whose field `d` of `4` bits is
the image of the digit `d`. -/
def invP (P : ℕ) : ℕ :=
  List.rec 0 (fun d _ ih => Nat.add (Nat.shiftLeft d (Nat.mul 4 (field 4 P d))) ih)
    [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

/-- The substitution of the signed permutation `i` of the outer letters, with `i` read modulo
`56`. -/
def HF (i : ℕ) : ℕ → ℕ := field 4 (nth 0 hpF (Nat.mod i 56))

/-- The substitution of the inverse of the signed permutation `i` of the outer letters, with `i`
read modulo `56`. -/
def HB (i : ℕ) : ℕ → ℕ := field 4 (invP (nth 0 hpF (Nat.mod i 56)))

/-- The substitution of the relabelling `i`, with `i` read modulo `468`. -/
def RF (i : ℕ) : ℕ → ℕ := field 4 (nth 0 relF (Nat.mod i 468))

/- The inverse of the relabelling `i`. -/
private def RB (i : ℕ) : ℕ → ℕ := field 4 (invP (nth 0 relF (Nat.mod i 468)))

set_option maxRecDepth 100000 in
private theorem pt_ok : allB (fun i => okPair (F i) (B i)) 118 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem hp_ok : allB (fun i => okPair (HF i) (HB i) && chkL [HF i]) 56 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem rel_ok : allB (fun i => okPair (RF i) (RB i) && chkL [RF i]) 468 = true := by
  decide +kernel

/-! ### The automorphisms of the tables -/

open Classical in
/-- An automorphism of the free group of rank `n` that `f` describes and whose inverse `g`
describes, if there is one, and the identity otherwise. -/
noncomputable def autS (n : ℕ) (f g : ℕ → ℕ) : MulAut (FreeGroup (Fin n)) :=
  if h : ∃ α, Rep f α ∧ Rep g α⁻¹ then h.choose else 1

private theorem autS_rep {n : ℕ} (hn : 6 ≤ n) {f g : ℕ → ℕ} (h : okPair f g = true) :
    Rep f (autS n f g) ∧ Rep g (autS n f g)⁻¹ := by
  rw [autS, dite_eq_left (exists_rep hn h)]
  exact (exists_rep hn h).choose_spec

/-- The automorphism of the point `i`: the one that `F i` describes and whose inverse `B i`
describes, if there is one, and the identity otherwise. -/
noncomputable def pt (n i : ℕ) : MulAut (FreeGroup (Fin n)) := autS n (F i) (B i)

/-- The automorphism of the signed permutation `i` of the outer letters: the one that `HF i`
describes and whose inverse `HB i` describes, if there is one, and the identity otherwise. -/
noncomputable def hp (n i : ℕ) : MulAut (FreeGroup (Fin n)) := autS n (HF i) (HB i)

/- The relabelling `i`. -/
private noncomputable def rel (n i : ℕ) : MulAut (FreeGroup (Fin n)) := autS n (RF i) (RB i)

section

variable {n : ℕ} (hn : 6 ≤ n)
include hn

/-- For `n ≥ 6`, the substitution `F i` describes the automorphism `pt n i` and `B i` describes its
inverse. -/
theorem pt_rep (i : ℕ) : Rep (F i) (pt n i) ∧ Rep (B i) (pt n i)⁻¹ :=
  autS_rep hn (of_allB_mod (by norm_num) pt_ok (fun i => by simp only [F, B, mod_idem]) i)

/-- For `n ≥ 6`, the substitution `HF i` describes the automorphism `hp n i`, `HB i` describes its
inverse, and `hp n i` is a signed permutation of the generators. -/
theorem hp_rep (i : ℕ) : (Rep (HF i) (hp n i) ∧ Rep (HB i) (hp n i)⁻¹) ∧
    hp n i ∈ signedPerm (Fin n) := by
  have h := of_allB_mod (by norm_num) hp_ok (fun i => by simp only [HF, HB, mod_idem]) i
  rw [Bool.and_eq_true] at h
  have hr := autS_rep hn h.1
  exact ⟨hr, by simpa [compL, hp] using chain_mem hn (.cons hr.1 .nil) h.2⟩

private theorem rel_rep (i : ℕ) : Rep (RF i) (rel n i) ∧ rel n i ∈ signedPerm (Fin n) := by
  have h := of_allB_mod (by norm_num) rel_ok (fun i => by simp only [RF, RB, mod_idem]) i
  rw [Bool.and_eq_true] at h
  have hr := autS_rep hn h.1
  exact ⟨hr.1, by simpa [compL, rel] using chain_mem hn (.cons hr.1 .nil) h.2⟩

end

/-! ### Table entries -/

/-- The index of the point that is the element of the Klein four-group with the middle index `h`:
`0`, the identity, for `h = 56`, and `h + 50` otherwise. -/
def kpt (h : ℕ) : ℕ := Bool.rec (Nat.add h 50) 0 (Nat.beq h 56)

/-- The middle factor with index `h`: the signed permutation `hp n h` of the outer letters for
`h ≤ 55`, and the element `pt n (kpt h)` of the Klein four-group otherwise. -/
noncomputable def mid (n h : ℕ) : MulAut (FreeGroup (Fin n)) :=
  Bool.rec (pt n (kpt h)) (hp n h) (Nat.ble h 55)

/-- The substitutions of the product `(pt l)⁻¹ * mid h * pt r`, in the order in which they are
applied. -/
def chain (l h r : ℕ) : List (ℕ → ℕ) :=
  Bool.rec [F r, F (kpt h), B l] [F r, fun d => B l (HF h d)] (Nat.ble h 55)

/-- The substitutions of the inverse of the product `(pt l)⁻¹ * mid h * pt r`, in the order in which
they are applied. -/
def chainInv (l h r : ℕ) : List (ℕ → ℕ) :=
  Bool.rec [F l, B (kpt h), B r] [F l, fun d => B r (HB h d)] (Nat.ble h 55)

/-- The representative `(pt l)⁻¹ * hp h * pt r` of the class `c`, with `l`, `h` and `r` from the
table `crep`. -/
noncomputable def cg (n c : ℕ) : MulAut (FreeGroup (Fin n)) :=
  (pt n (Nat.mod (nth 0 crep c) 128))⁻¹ * hp n (Nat.mod (Nat.div (nth 0 crep c) 128) 128) *
    pt n (Nat.div (nth 0 crep c) 16384)

/-- The substitutions of the product `(cg c)⁻¹ * ρ` for the relabelling `ρ` with index `i`, in the
order in which they are applied. -/
def closing (c i : ℕ) : List (ℕ → ℕ) :=
  [fun d => F (Nat.mod (nth 0 crep c) 128) (RF i d),
    fun d => B (Nat.div (nth 0 crep c) 16384) (HB (Nat.mod (Nat.div (nth 0 crep c) 128) 128) d)]

/-- The test of the table entry `e` for the product `(pt l)⁻¹ * mid h * pt r`. The entry names a
class `c`, a relabelling `ρ`, and either this product or its inverse. The test is whether
`(cg c)⁻¹ * ρ` times the one it names sends each of the first six generators to a single letter. -/
def ent (l h r e : ℕ) : Bool :=
  chkL (List.append (Bool.rec (chainInv l h r) (chain l h r) (Nat.beq (Nat.div e 131072) 0))
    (closing (Nat.mod e 256) (Nat.mod (Nat.div e 256) 512)))

/-- A field of `4` bits is less than `16`. -/
theorem field4_lt (P d : ℕ) : field 4 P d < 16 := Nat.mod_lt _ (by norm_num)

private theorem compL_append {G : Type*} [Group G] (as bs : List G) :
    compL (List.append as bs) = compL bs * compL as := by
  induction as with
  | nil => simp [compL]
  | cons a as ih =>
    change compL (List.append as bs) * a = _
    rw [ih]; simp [compL, mul_assoc]

private theorem forall₂_append {α β : Type*} {r : α → β → Prop} {a b : List α} {c d : List β}
    (h : List.Forall₂ r a c) (h' : List.Forall₂ r b d) :
    List.Forall₂ r (List.append a b) (List.append c d) := by
  induction h with
  | nil => exact h'
  | cons hab _ ih => exact .cons hab ih

section

variable {n : ℕ} (hn : 6 ≤ n)
include hn

private theorem chain_rep (l h r : ℕ) : ∃ as, List.Forall₂ Rep (chain l h r) as ∧
    compL as = (pt n l)⁻¹ * mid n h * pt n r := by
  unfold chain mid
  cases Nat.ble h 55 with
  | false =>
    exact ⟨[_, _, _], .cons (pt_rep hn r).1 (.cons (pt_rep hn _).1 (.cons (pt_rep hn l).2 .nil)),
      by simp [compL]⟩
  | true =>
    exact ⟨[_, _], .cons (pt_rep hn r).1 (.cons
      ((pt_rep hn l).2.comp (hp_rep hn h).1.1 fun _ _ => field4_lt _ _) .nil), by simp [compL]⟩

private theorem chainInv_rep (l h r : ℕ) : ∃ as, List.Forall₂ Rep (chainInv l h r) as ∧
    compL as = ((pt n l)⁻¹ * mid n h * pt n r)⁻¹ := by
  unfold chainInv mid
  cases Nat.ble h 55 with
  | false =>
    exact ⟨[_, _, _], .cons (pt_rep hn l).1 (.cons (pt_rep hn _).2 (.cons (pt_rep hn r).2 .nil)),
      by simp [compL, mul_assoc]⟩
  | true =>
    exact ⟨[_, _], .cons (pt_rep hn l).1 (.cons
      ((pt_rep hn r).2.comp (hp_rep hn h).1.2 fun _ _ => field4_lt _ _) .nil),
      by simp [compL, mul_assoc]⟩

private theorem closing_rep (c i : ℕ) : ∃ as, List.Forall₂ Rep (closing c i) as ∧
    compL as = (cg n c)⁻¹ * rel n i :=
  ⟨[_, _], .cons ((pt_rep hn _).1.comp (rel_rep hn i).1 fun _ _ => field4_lt _ _)
    (.cons ((pt_rep hn _).2.comp (hp_rep hn _).1.2 fun _ _ => field4_lt _ _) .nil),
    by simp [compL, cg, mul_assoc]⟩

/- A checked table entry gives the double coset of the product or of its inverse. -/
private theorem ent_mem {l h r e : ℕ} (he : ent l h r e = true) :
    ∃ i, ∃ s ∈ signedPerm (Fin n),
      (pt n l)⁻¹ * mid n h * pt n r = (rel n i)⁻¹ * cg n (e % 256) * s ∨
        ((pt n l)⁻¹ * mid n h * pt n r)⁻¹ = (rel n i)⁻¹ * cg n (e % 256) * s := by
  unfold ent at he
  obtain ⟨bs, hb, hb'⟩ := closing_rep hn (Nat.mod e 256) (Nat.mod (Nat.div e 256) 512)
  refine ⟨Nat.mod (Nat.div e 256) 512, ?_⟩
  cases hf : Nat.beq (Nat.div e 131072) 0 with
  | false =>
    rw [hf] at he
    obtain ⟨as, ha, ha'⟩ := chainInv_rep hn l h r
    have hm := chain_mem hn (forall₂_append ha hb) he
    rw [compL_append, ha', hb'] at hm
    exact ⟨_, hm, .inr (by change _ = _ * cg n (Nat.mod e 256) * _; group)⟩
  | true =>
    rw [hf] at he
    obtain ⟨as, ha, ha'⟩ := chain_rep hn l h r
    have hm := chain_mem hn (forall₂_append ha hb) he
    rw [compL_append, ha', hb'] at hm
    exact ⟨_, hm, .inl (by change _ = _ * cg n (Nat.mod e 256) * _; group)⟩

end

/-! ### Orbit maps -/

section

open scoped InnerProductSpace

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The map `u` behaves like the orbit map `g ↦ g v` of a vector `v` that is fixed by the signed
permutations, for an orthogonal representation: it does not change under right multiplication by
signed permutations, and left multiplication keeps the inner products of its values. -/
structure IsOrbitMap (u : MulAut (FreeGroup (Fin n)) → E) : Prop where
  /-- Right multiplication by a signed permutation does not change the value. -/
  mul_right : ∀ g, ∀ h ∈ signedPerm (Fin n), u (g * h) = u g
  /-- Left multiplication keeps the inner products of the values. -/
  inner_mul_left : ∀ a g h, ⟪u (a * g), u (a * h)⟫_ℝ = ⟪u g, u h⟫_ℝ

/-- The matrix coefficient of an orbit map: the inner product of `u 1` and `u g`. -/
noncomputable def kk (u : MulAut (FreeGroup (Fin n)) → E) (g : MulAut (FreeGroup (Fin n))) : ℝ :=
  ⟪u 1, u g⟫_ℝ

variable {u : MulAut (FreeGroup (Fin n)) → E} (hu : IsOrbitMap u)
include hu

/-- For an orbit map `u`, the inner product of `u a` and `u b` is the matrix coefficient at
`a⁻¹ * b`. -/
theorem IsOrbitMap.inner_eq (a b : MulAut (FreeGroup (Fin n))) :
    ⟪u a, u b⟫_ℝ = kk u (a⁻¹ * b) := by
  rw [kk, ← hu.inner_mul_left a 1, mul_one, mul_inv_cancel_left]

/-- The matrix coefficient of an orbit map has the same value at `g⁻¹` and at `g`. -/
theorem IsOrbitMap.kk_inv (g : MulAut (FreeGroup (Fin n))) : kk u g⁻¹ = kk u g := by
  rw [← mul_one g⁻¹, ← hu.inner_eq, real_inner_comm, kk]

private theorem IsOrbitMap.kk_mul {r s : MulAut (FreeGroup (Fin n))} (hr : r ∈ signedPerm (Fin n))
    (hs : s ∈ signedPerm (Fin n)) (g : MulAut (FreeGroup (Fin n))) :
    kk u (r * g * s) = kk u g := by
  rw [kk, hu.mul_right _ s hs, ← hu.mul_right 1 r hr, one_mul, kk, ← hu.inner_mul_left r 1 g,
    mul_one]

/-- The matrix coefficient of an orbit map is at most its value at `1`. -/
theorem IsOrbitMap.kk_le (g : MulAut (FreeGroup (Fin n))) : kk u g ≤ kk u 1 := by
  have h1 : ‖u g‖ = ‖u 1‖ := by
    have h := hu.inner_mul_left g 1 1
    rw [mul_one, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
  calc kk u g ≤ ‖u 1‖ * ‖u g‖ := real_inner_le_norm _ _
    _ = kk u 1 := by rw [h1, kk, real_inner_self_eq_norm_mul_norm]

/-- **Reading an inner product from a table.** Let `n ≥ 6`, let `u` be an orbit map, and let the
table entry `e` pass the check `ent l h r e`. Then the matrix coefficient of `u` at
`(pt n l)⁻¹ * mid n h * pt n r` is its value at the representative of the class `e % 256`. -/
theorem kk_of_ent (hn : 6 ≤ n) {l h r e : ℕ} (he : ent l h r e = true) :
    kk u ((pt n l)⁻¹ * mid n h * pt n r) = kk u (cg n (e % 256)) := by
  obtain ⟨i, s, hs, h | h⟩ := ent_mem hn he
  · rw [h, hu.kk_mul (inv_mem (rel_rep hn i).2) hs]
  · rw [← hu.kk_inv, h, hu.kk_mul (inv_mem (rel_rep hn i).2) hs]

end

end MathlibExt.GroupTheory.AutFreeGroupPropertyT
