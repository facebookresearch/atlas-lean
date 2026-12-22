/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Set.Finite.List
import Mathlib.Order.Bounds.Basic

/-!
# Thompson's group `V` acting on Cantor space

Points of Cantor space are infinite binary sequences `ℕ → Bool`; `Cantor.pre w p` prepends the
finite word `w` to `p`. A permutation `f` *follows the rule* `w ↦ v` (`Cantor.Rule f w v`) if
`f (pre w q) = pre v q` for every `q`: on the cone of sequences beginning with `w`, it replaces
that prefix with `v`. Thompson's group `V` (`ThompsonV.V`) consists of the permutations that, for
some depth `n`, follow a rule on the cone of every word of length `n`.

`ThompsonV.iota w` embeds the permutation group into itself: `iota w f` acts as `f` on the cone of
`w` (after removing the prefix `w`) and as the identity elsewhere. Conjugating `iota w f` by a
permutation that follows the rule `w ↦ w'` gives `iota w' f` (`ThompsonV.conj_iota`).
-/

@[expose] public section

namespace ThompsonV

/- The Cantor space of infinite binary sequences. -/
abbrev Cantor : Type := ℕ → Bool

namespace Cantor

/- Prepend one bit to a sequence. -/
def cons (b : Bool) (p : Cantor) : Cantor
  | 0 => b
  | n + 1 => p n

/- Remove the first bit of a sequence. -/
def tail (p : Cantor) : Cantor := fun n => p (n + 1)

@[simp] theorem cons_zero (b : Bool) (p : Cantor) : cons b p 0 = b := rfl

@[simp] theorem cons_succ (b : Bool) (p : Cantor) (n : ℕ) : cons b p (n + 1) = p n := rfl

@[simp] theorem tail_cons (b : Bool) (p : Cantor) : tail (cons b p) = p := rfl

@[simp] theorem cons_tail (p : Cantor) : cons (p 0) (tail p) = p := by
  funext n
  cases n <;> rfl

theorem cons_inj {b c : Bool} {p q : Cantor} : cons b p = cons c q ↔ b = c ∧ p = q := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrArg tail h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/- Prepend a finite word to a sequence. -/
def pre (w : List Bool) (p : Cantor) : Cantor := w.foldr cons p

@[simp] theorem pre_nil (p : Cantor) : pre [] p = p := rfl

@[simp] theorem pre_cons (b : Bool) (w : List Bool) (p : Cantor) :
    pre (b :: w) p = cons b (pre w p) := rfl

theorem pre_append (v w : List Bool) (p : Cantor) : pre (v ++ w) p = pre v (pre w p) :=
  List.foldr_append

theorem pre_inj {w : List Bool} {p q : Cantor} : pre w p = pre w q ↔ p = q := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [cons_inj, ih]

/- The first `n` bits of a sequence. -/
def take : ℕ → Cantor → List Bool
  | 0, _ => []
  | n + 1, p => p 0 :: take n (tail p)

/- A sequence with its first `n` bits removed. -/
def drop : ℕ → Cantor → Cantor
  | 0, p => p
  | n + 1, p => drop n (tail p)

@[simp] theorem length_take (n : ℕ) (p : Cantor) : (take n p).length = n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp [take, ih]

theorem pre_take_drop (n : ℕ) (p : Cantor) : pre (take n p) (drop n p) = p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp [take, drop, ih]

@[simp] theorem take_pre (w : List Bool) (p : Cantor) : take w.length (pre w p) = w := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [take, ih]

@[simp] theorem drop_pre (w : List Bool) (p : Cantor) : drop w.length (pre w p) = p := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [drop, ih]

theorem pre_eq_pre {v w : List Bool} {p q : Cantor} (h : v.length = w.length) :
    pre v p = pre w q ↔ v = w ∧ p = q := by
  constructor
  · intro e
    have h1 := take_pre v p
    have h2 := drop_pre v p
    rw [e, h] at h1 h2
    rw [take_pre] at h1
    rw [drop_pre] at h2
    exact ⟨h1.symm, h2.symm⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/- If `pre v p = pre w q` and `v` is not longer than `w`, then `w = v ++ r` and `p = pre r q`
for some word `r`. -/
theorem pre_eq_pre_of_le {v w : List Bool} {p q : Cantor} (h : v.length ≤ w.length)
    (e : pre v p = pre w q) : ∃ r, w = v ++ r ∧ p = pre r q := by
  refine ⟨w.drop v.length, ?_, ?_⟩
  · have : w.take v.length = v := by
      have e' : pre v p = pre (w.take v.length) (pre (w.drop v.length) q) := by
        rw [← pre_append, List.take_append_drop, e]
      exact ((pre_eq_pre (by simp [h])).mp e').1.symm
    conv_lhs => rw [← List.take_append_drop v.length w, this]
  · have e' : pre v p = pre (w.take v.length) (pre (w.drop v.length) q) := by
      rw [← pre_append, List.take_append_drop, e]
    exact ((pre_eq_pre (by simp [h])).mp e').2

theorem take_pre_of_le {k : ℕ} {w : List Bool} (h : k ≤ w.length) (q : Cantor) :
    take k (pre w q) = w.take k := by
  induction w generalizing k with
  | nil =>
    obtain rfl : k = 0 := by simpa using h
    rfl
  | cons b w ih =>
    cases k with
    | zero => rfl
    | succ k => simp [take, ih (by simpa using h)]

theorem mem_cone_iff (w : List Bool) (p : Cantor) :
    (∃ q, p = pre w q) ↔ take w.length p = w := by
  constructor
  · rintro ⟨q, rfl⟩
    exact take_pre w q
  · intro h
    refine ⟨drop w.length p, ?_⟩
    conv_lhs => rw [← pre_take_drop w.length p, h]

/- Two maps agree if they agree on the cone of every word of a fixed length. -/
theorem ext_pre (k : ℕ) {f g : Cantor → Cantor}
    (h : ∀ w : List Bool, w.length = k → ∀ q, f (pre w q) = g (pre w q)) : f = g := by
  funext p
  rw [← pre_take_drop k p]
  exact h _ (length_take k p) _

/- `f` follows the rule `w ↦ v`: it replaces the prefix `w` by `v` on the cone of `w`. -/
def Rule (f : Cantor → Cantor) (w v : List Bool) : Prop := ∀ q, f (pre w q) = pre v q

theorem Rule.append {f : Cantor → Cantor} {w v : List Bool} (h : Rule f w v) (r : List Bool) :
    Rule f (w ++ r) (v ++ r) := fun q => by rw [pre_append, h, pre_append]

theorem Rule.comp {f g : Cantor → Cantor} {w v z : List Bool} (hg : Rule g w v)
    (hf : Rule f v z) : Rule (f ∘ g) w z := fun q => by simp [Function.comp, hg q, hf q]

theorem Rule.inv {f : Equiv.Perm Cantor} {w v : List Bool} (h : Rule f w v) : Rule ⇑f⁻¹ v w :=
  fun q => by rw [← h q]; simp

end Cantor

open Cantor

/- `f` follows a rule on the cone of every word of length `n`. -/
def Uniform (f : Cantor → Cantor) (n : ℕ) : Prop :=
  ∀ w : List Bool, w.length = n → ∃ v, Rule f w v

theorem Uniform.mono {f : Cantor → Cantor} {n m : ℕ} (h : Uniform f n) (hnm : n ≤ m) :
    Uniform f m := by
  intro w hw
  obtain ⟨v, hv⟩ := h (w.take n) (by simp [hw, hnm])
  refine ⟨v ++ w.drop n, ?_⟩
  have := hv.append (w.drop n)
  rwa [List.take_append_drop] at this

private theorem Uniform.mul {f g : Cantor → Cantor} {n m : ℕ} (hf : Uniform f n)
    (hg : Uniform g m) : Uniform (f ∘ g) (m + n) := by
  intro w hw
  obtain ⟨v, hv⟩ := hg (w.take m) (by simp [hw])
  have hv' : Rule g w (v ++ w.drop m) := by
    have := hv.append (w.drop m)
    rwa [List.take_append_drop] at this
  have hlen : n ≤ (v ++ w.drop m).length := by
    simp only [List.length_append, List.length_drop]
    omega
  obtain ⟨z, hz⟩ := hf ((v ++ w.drop m).take n) (List.length_take_of_le hlen)
  have hz' : Rule f (v ++ w.drop m) (z ++ (v ++ w.drop m).drop n) := by
    have := hz.append ((v ++ w.drop m).drop n)
    rwa [List.take_append_drop] at this
  exact ⟨_, hv'.comp hz'⟩

private theorem Uniform.inv {f : Equiv.Perm Cantor} {n : ℕ} (hf : Uniform f n) :
    ∃ L, Uniform ⇑f⁻¹ L := by
  have hf' : ∀ w : List Bool, ∃ v : List Bool, w.length = n → Rule f w v := by
    intro w
    by_cases hw : w.length = n
    · obtain ⟨v, hv⟩ := hf w hw
      exact ⟨v, fun _ => hv⟩
    · exact ⟨[], fun h => absurd h hw⟩
  choose v hv using hf'
  have hfin : {w : List Bool | w.length = n}.Finite := List.finite_length_eq Bool n
  obtain ⟨L, hL⟩ := (hfin.image fun w => (v w).length).bddAbove
  refine ⟨L, fun z hz => ?_⟩
  let p0 := f⁻¹ (pre z (fun _ => false))
  let w := take n p0
  have hw : w.length = n := length_take n p0
  have hfp : f (pre w (drop n p0)) = pre z (fun _ => false) := by
    simp only [w, pre_take_drop, p0]
    simp
  rw [hv w hw] at hfp
  have hle : (v w).length ≤ z.length := by
    rw [hz]
    exact hL ⟨w, hw, rfl⟩
  obtain ⟨r, hr, -⟩ := pre_eq_pre_of_le hle hfp
  refine ⟨w ++ r, ?_⟩
  have := (hv w hw).append r
  rw [← hr] at this
  exact this.inv

/-- **Thompson's group $V$.** Let $C = \{0,1\}^{\mathbb N}$ be the Cantor space of infinite binary
sequences (sequences of Booleans, with $0$ for false and $1$ for true), and for a finite binary word
$w$ and a sequence $q$ write $wq$ for $w$ followed by $q$. This is the subgroup of the group of all
permutations of $C$, under composition $(fg)(p) = f(g(p))$, consisting of the permutations $f$ for
which there is a length $n \ge 0$ such that for every word $w$ of length $n$ there is a word $v$
with $f(wq) = vq$ for every sequence $q$.

Source: Thompson's group $V$ is defined in [J. W. Cannon, W. J. Floyd and W. R. Parry, *Introductory
notes on Richard Thompson's groups* (§6)](https://doi.org/10.5169/seals-87877)
(not read; unverified). The description used here, by prefix replacement on all cones of one depth,
is derived here. -/
def V : Subgroup (Equiv.Perm Cantor) where
  carrier := {f | ∃ n, Uniform f n}
  one_mem' := ⟨0, fun w _ => ⟨w, fun _ => rfl⟩⟩
  mul_mem' := by
    rintro f g ⟨n, hf⟩ ⟨m, hg⟩
    exact ⟨m + n, hf.mul hg⟩
  inv_mem' := by
    rintro f ⟨n, hf⟩
    exact hf.inv

theorem mem_V {f : Equiv.Perm Cantor} : f ∈ V ↔ ∃ n, Uniform f n := Iff.rfl

/-! ### The embeddings `iota w` -/

/- Act by `f` on the cone of `w` and by the identity elsewhere. -/
def iotaFun (w : List Bool) (f : Cantor → Cantor) (p : Cantor) : Cantor :=
  if take w.length p = w then pre w (f (drop w.length p)) else p

theorem iotaFun_pre (w : List Bool) (f : Cantor → Cantor) (q : Cantor) :
    iotaFun w f (pre w q) = pre w (f q) := by
  simp [iotaFun]

theorem iotaFun_of_ne {w : List Bool} {p : Cantor} (h : take w.length p ≠ w)
    (f : Cantor → Cantor) : iotaFun w f p = p := by
  simp [iotaFun, h]

private theorem iotaFun_comp (w : List Bool) (f g : Cantor → Cantor) :
    iotaFun w f ∘ iotaFun w g = iotaFun w (f ∘ g) := by
  funext p
  by_cases h : take w.length p = w
  · obtain ⟨q, rfl⟩ := (mem_cone_iff w p).mpr h
    simp [iotaFun_pre]
  · simp [iotaFun_of_ne h]

private theorem iotaFun_id (w : List Bool) : iotaFun w id = id := by
  funext p
  by_cases h : take w.length p = w
  · obtain ⟨q, rfl⟩ := (mem_cone_iff w p).mpr h
    simp [iotaFun_pre]
  · simp [iotaFun_of_ne h]

/- The embedding of the permutation group of Cantor space into itself acting on the cone of
`w`: `iota w f (w q) = w (f q)`, and `iota w f` fixes every sequence not beginning with `w`. -/
def iota (w : List Bool) : Equiv.Perm Cantor →* Equiv.Perm Cantor where
  toFun f :=
    { toFun := iotaFun w f
      invFun := iotaFun w f.symm
      left_inv := fun p => by
        change (iotaFun w f.symm ∘ iotaFun w f) p = p
        rw [iotaFun_comp, show (f.symm ∘ f : Cantor → Cantor) = id from funext f.symm_apply_apply,
          iotaFun_id]
        rfl
      right_inv := fun p => by
        change (iotaFun w f ∘ iotaFun w f.symm) p = p
        rw [iotaFun_comp, show (f ∘ f.symm : Cantor → Cantor) = id from funext f.apply_symm_apply,
          iotaFun_id]
        rfl }
  map_one' := by
    ext p : 1
    change iotaFun w id p = p
    rw [iotaFun_id]
    rfl
  map_mul' f g := by
    ext p : 1
    change iotaFun w (f ∘ g) p = (iotaFun w f ∘ iotaFun w g) p
    rw [iotaFun_comp]

theorem iota_apply (w : List Bool) (f : Equiv.Perm Cantor) (p : Cantor) :
    iota w f p = iotaFun w f p := rfl

@[simp] theorem iota_pre (w : List Bool) (f : Equiv.Perm Cantor) (q : Cantor) :
    iota w f (pre w q) = pre w (f q) := iotaFun_pre w f q

theorem iota_of_ne {w : List Bool} {p : Cantor} (h : take w.length p ≠ w)
    (f : Equiv.Perm Cantor) : iota w f p = p := iotaFun_of_ne h f

theorem iota_nil (f : Equiv.Perm Cantor) : iota [] f = f := by
  ext p : 1
  simp [iota_apply, iotaFun, take, drop]

theorem iota_append (v w : List Bool) (f : Equiv.Perm Cantor) :
    iota (v ++ w) f = iota v (iota w f) := by
  ext p : 1
  by_cases hv : take v.length p = v
  · obtain ⟨q, rfl⟩ := (mem_cone_iff v p).mpr hv
    rw [iota_pre]
    by_cases hw : take w.length q = w
    · obtain ⟨r, rfl⟩ := (mem_cone_iff w q).mpr hw
      rw [← pre_append, iota_pre, iota_pre, pre_append]
    · rw [iota_of_ne hw, iota_of_ne]
      intro h
      apply hw
      have := (mem_cone_iff (v ++ w) (pre v q)).mpr h
      obtain ⟨r, hr⟩ := this
      rw [pre_append, pre_inj] at hr
      rw [hr, take_pre]
  · rw [iota_of_ne hv, iota_of_ne]
    intro h
    apply hv
    obtain ⟨r, hr⟩ := (mem_cone_iff (v ++ w) p).mpr h
    rw [hr, pre_append, take_pre]

theorem iota_injective (w : List Bool) : Function.Injective (iota w) := by
  intro f g h
  ext q : 1
  have := congrArg (fun k : Equiv.Perm Cantor => k (pre w q)) h
  simpa [pre_inj] using this

theorem Cantor.Rule.iota {f : Equiv.Perm Cantor} {z v : List Bool} (h : Rule f z v)
    (w : List Bool) :
    Rule (ThompsonV.iota w f) (w ++ z) (w ++ v) := fun q => by
  rw [pre_append, iota_pre, h, pre_append]

theorem iota_mem {f : Equiv.Perm Cantor} (hf : f ∈ V) (w : List Bool) : iota w f ∈ V := by
  obtain ⟨n, hn⟩ := hf
  refine ⟨w.length + n, fun z hz => ?_⟩
  by_cases hzw : z.take w.length = w
  · obtain ⟨v, hv⟩ := hn (z.drop w.length) (by simp [hz])
    refine ⟨w ++ v, ?_⟩
    have e : z = w ++ z.drop w.length := by
      conv_lhs => rw [← List.take_append_drop w.length z]
      rw [hzw]
    rw [e]
    exact hv.iota w
  · refine ⟨z, fun q => iota_of_ne ?_ f⟩
    rwa [take_pre_of_le (by omega)]

/- Conjugating `iota w f` by a permutation that follows the rule `w ↦ w'` gives `iota w' f`. -/
theorem conj_iota {c : Equiv.Perm Cantor} {w w' : List Bool} (hc : Rule c w w')
    (f : Equiv.Perm Cantor) : c * iota w f * c⁻¹ = iota w' f := by
  ext p : 1
  simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  by_cases h : take w'.length p = w'
  · obtain ⟨q, rfl⟩ := (mem_cone_iff w' p).mpr h
    rw [hc.inv q, iota_pre, hc, iota_pre]
  · rw [iota_of_ne h, iota_of_ne]
    · simp
    intro h'
    apply h
    obtain ⟨q, hq⟩ := (mem_cone_iff w _).mpr h'
    have : p = c (pre w q) := by rw [← hq]; simp
    rw [this, hc, take_pre]

end ThompsonV
