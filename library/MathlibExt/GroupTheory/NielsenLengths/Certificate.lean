/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.NielsenLengths.Reduction
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Ring

/-!
# Contracting integer rows with signed word lengths

For a symmetric positive semidefinite form, the contraction against the
matrix of dot products of integer rows is nonnegative. We pair each row
with itself and all subsequent rows, doubling the off-diagonal terms. Each entry can be
a signed sum of lengths. A reduced basis check allows terms in that sum
to be replaced by representatives before collecting coefficients.
-/

@[expose] public section

namespace MathlibExt.NielsenLengths

variable {X W : Type}

/-- Evaluate a list of terms with integer coefficients at a real function. -/
noncomputable def value (f : W → ℝ) (t : List (ℤ × W)) : ℝ :=
  (t.map fun a => (a.1 : ℝ) * f a.2).sum

/-- Dot product over the common prefix, equivalently using zero padding. -/
def pairRows (x y : List ℤ) := (List.zipWith (· * ·) x y).sum

/-- A row of a triangular sum with diagonal multiplicity one and off-diagonal
multiplicity two. The row labels select entries of a symmetric form. -/
def triangle (a : List ℤ × X) (tail : List (List ℤ × X)) : List (ℤ × X × X) :=
  (pairRows a.1 a.1, a.2, a.2) ::
    tail.map fun b => (2 * pairRows a.1 b.1, a.2, b.2)

/-- Concatenate the triangular rows of the integer contraction. -/
def contraction : List (List ℤ × X) → List (ℤ × X × X)
  | [] => []
  | a :: t => triangle a t ++ contraction t

/-- Nonnegativity of the kernel’s quadratic form on all finite lists of integer weights. -/
def Positive (G : X × X → ℝ) : Prop :=
  ∀ t : List (ℤ × X),
    0 ≤ (t.map fun a => (t.map fun b => (a.1 : ℝ) * b.1 * G (a.2, b.2)).sum).sum

private theorem pairRows_symm (x y : List ℤ) : pairRows x y = pairRows y x := by
  unfold pairRows
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons a x ih =>
    cases y with
    | nil => rfl
    | cons b y => simp [ih, mul_comm a b]

private noncomputable def total (G : X × X → ℝ) (t : List (List ℤ × X)) : ℝ :=
  (t.map fun a => (t.map fun b => (pairRows a.1 b.1 : ℝ) * G (a.2, b.2)).sum).sum

private theorem total_eq (G : X × X → ℝ) (symm : ∀ i j, G (i, j) = G (j, i))
    (t : List (List ℤ × X)) : value G (contraction t) = total G t := by
  induction t with
  | nil => simp [total, value, contraction]
  | cons a t ih =>
    have h : ∀ b : List ℤ × X,
        (pairRows b.1 a.1 : ℝ) * G (b.2, a.2) = (pairRows a.1 b.1 : ℝ) * G (a.2, b.2) := by
      intro b
      rw [pairRows_symm, symm]
    unfold value at ih ⊢
    simp only [contraction, List.map_append, List.sum_append, ih, total, triangle, List.map_cons,
      List.map_map, Function.comp_def, List.sum_cons, Int.cast_mul, Int.cast_ofNat, h]
    simp_rw [mul_assoc, two_mul, List.sum_map_add]
    ring

private theorem pairRows_head (x y : List ℤ) :
    pairRows x y = x.headD 0 * y.headD 0 + pairRows x.tail y.tail := by
  cases x <;> cases y <;> simp [pairRows]

private theorem total_nonneg (G : X × X → ℝ) (pos : Positive G)
    (n : ℕ) (t : List (List ℤ × X)) (bound : ∀ a ∈ t, a.1.length ≤ n) :
    0 ≤ total G t := by
  induction n generalizing t with
  | zero =>
    unfold total
    apply le_of_eq
    symm
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    have : a.1 = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (bound a ha))
    simp [this, pairRows]
  | succ n ih =>
    have hi := ih (t.map fun a => (a.1.tail, a.2)) (by
      intro a ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      simp only [List.length_tail]
      have := bound b hb
      omega)
    have hp := pos (t.map fun a => (a.1.headD 0, a.2))
    unfold total at hi ⊢
    simp only [List.map_map, Function.comp_def] at hi hp
    refine le_of_le_of_eq (add_nonneg hp hi) ?_
    rw [← List.sum_map_add]
    congr 1
    apply List.map_congr_left
    intro a _
    rw [← List.sum_map_add]
    congr 1
    apply List.map_congr_left
    intro b _
    rw [pairRows_head a.1 b.1, Int.cast_add, Int.cast_mul, add_mul]

/-- Contracting a symmetric kernel nonnegative on every finite list of
integer weights against the dot products of any finite list of integer
rows gives a nonnegative result. Rows may have different lengths. -/
theorem contraction_nonneg (G : X × X → ℝ) (symm : ∀ i j, G (i, j) = G (j, i))
    (pos : Positive G) (t : List (List ℤ × X)) : 0 ≤ value G (contraction t) := by
  rw [total_eq G symm]
  apply total_nonneg G pos (t.map fun a => a.1.length).sum
  intro a ha
  exact List.le_sum_of_mem (List.mem_map_of_mem ha)

/-- Add coefficients of adjacent equal keys, retaining zero coefficients. -/
def combine : List (ℤ × ℕ) → List (ℤ × ℕ)
  | [] => []
  | a :: t =>
    match combine t with
    | [] => [a]
    | b :: l => if a.2 = b.2 then (a.1 + b.1, a.2) :: l else a :: b :: l

/-- Partition by the low `k` bits of each key, starting with the most significant
of those bits. Structural recursion permits direct kernel evaluation. -/
def buckets : ℕ → List (ℤ × ℕ) → List (ℤ × ℕ)
  | 0, t => t
  | _+1, [] => []
  | _+1, [a] => [a]
  | k+1, a :: b :: t =>
    let p := fun z : ℤ × ℕ => !z.2.testBit k
    let l := a :: b :: t
    buckets k (l.filter p) ++ buckets k (l.filter fun z => !p z)

private theorem buckets_perm (k : ℕ) (t : List (ℤ × ℕ)) : (buckets k t).Perm t := by
  induction k generalizing t with
  | zero => exact List.Perm.refl _
  | succ k ih =>
    match t with
    | [] => exact List.Perm.refl _
    | [_] => exact List.Perm.refl _
    | a :: b :: t =>
      rw [buckets]
      exact ((ih _).append (ih _)).trans (List.filter_append_perm _ _)

/-- Group by the low 27 bits, enough to distinguish the eight-digit word
codes, then combine adjacent equal keys. -/
def collect (t : List (ℤ × ℕ)) := combine (buckets 27 t)

private theorem combine_value (f : ℕ → ℝ) (t : List (ℤ × ℕ)) :
    value f (combine t) = value f t := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    have e : value f (a :: t) = value f (a :: combine t) := by
      simp only [value, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
    rw [e, combine]
    cases combine t with
    | nil => rfl
    | cons b l =>
      dsimp only
      split
      · rename_i h
        simp [value, h, add_mul, add_assoc]
      · rfl

/-- Collecting integer coefficients preserves evaluation at every real function. -/
theorem collect_value (f : ℕ → ℝ) (t : List (ℤ × ℕ)) :
    value f (collect t) = value f t := by
  rw [collect, combine_value]
  exact ((buckets_perm 27 t).map (fun a => (a.1 : ℝ) * f a.2)).sum_eq

namespace Odd

/-- Words in Nielsen moves on five labels, enough for two triples sharing one label. -/
abbrev Word := List ((Fin 5 × Bool) × (Fin 5 × Bool))

/-- The last decimal digit encodes an index modulo five, positive for digits below five. -/
def signedDigit (d : ℕ) : Fin 5 × Bool := (⟨d % 5, by omega⟩, decide (d % 10 < 5))

/-- Read at most `k` moves from the least significant base-100 digits, stopping
at zero. Each nonzero digit is one plus the ordered pair of signed decimal
digits, with the changed letter first. An internal zero digit decodes as
the identity move at index zero. -/
def decode : ℕ → ℕ → Word
  | 0, _ => []
  | k+1, n =>
    if n = 0 then [] else
      let a := n % 100 - 1
      (signedDigit (a / 10), signedDigit a) :: decode k (n / 100)

/-- Replace labels 1 and 2 by 3 and 4 and optionally reverse the sign of
label 0. Labels 3 and 4 are left unchanged. -/
def copyLetter (flip : Bool) (x : Fin 5 × Bool) : Fin 5 × Bool :=
  if x.1 = 0 then (0, if flip then !x.2 else x.2)
  else if x.1 = 1 then (3, x.2) else if x.1 = 2 then (4, x.2) else x

/-- Read a row label as at most two moves on the first three letters,
reducing indices modulo three. -/
def baseWord (n : ℕ) : Word :=
  let f := fun x : Fin 5 × Bool => ((⟨x.1.val % 3, by omega⟩ : Fin 5), x.2)
  (decode 2 n).map fun (a,b) => (f a, f b)

/-- Spell the inverse of the first base word followed by the indicated copy
of the second. -/
def crossed (x y : ℕ) (flip : Bool) : Word :=
  ((baseWord x).reverse.map fun (a,b) => (a, b.1, !b.2)) ++
    (baseWord y).map fun (a,b) => (copyLetter flip a, copyLetter flip b)

/-- Twice the difference of the lengths for the flipped and unflipped copies.
This is the kernel tested on rows antisymmetric in the shared label. -/
noncomputable def kernel (D : MulAut (FreeGroup (Fin 5)) → ℝ) (xy : ℕ × ℕ) : ℝ :=
  2 * (D (evaluate (crossed xy.1 xy.2 true)) - D (evaluate (crossed xy.1 xy.2 false)))

/-- Expand each entry of a weighted sum of the kernel into two word lengths. -/
def expand (t : List (ℤ × ℕ × ℕ)) : List (ℤ × Word) :=
  t.flatMap fun (c,x,y) => [(2*c, crossed x y true), (-2*c, crossed x y false)]

private theorem expand_value (D : MulAut (FreeGroup (Fin 5)) → ℝ) (t : List (ℤ × ℕ × ℕ)) :
    value (D ∘ evaluate) (expand t) = value (kernel D) t := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    unfold value at ih ⊢
    simp only [expand, List.flatMap_cons, List.cons_append, List.nil_append,
      List.map_cons, List.sum_cons, kernel, Function.comp_apply, Int.cast_mul,
      Int.cast_neg, Int.cast_ofNat] at ih ⊢
    rw [ih]
    ring

/-- Take the inverse if requested by the flag. -/
def orient (flag : Bool) (g : MulAut (FreeGroup (Fin 5))) :=
  if flag then g⁻¹ else g

/-- A zero witness tests literal equality with the four-move decoding of `n`.
A nonzero witness has five signed digits giving the left relabeling, followed
by an integer whose low two bits choose inversions of the source and target.
The index map must be injective and the reduced basis check must pass. -/
def verify (w : Word) (n h : ℕ) : Bool :=
  if h = 0 then decide (w = decode 4 n) else
    let p := fun i : Fin 5 => signedDigit (h / 10 ^ i.val)
    let g := orient (decide (h / 100000 % 2 = 1)) (evaluate w)
    let k := orient (decide (h / 200000 % 2 = 1)) (evaluate (decode 4 n))
    decide (∀ i j, (p i).1 = (p j).1 → i = j) &&
      decide (∀ i, (k⁻¹ (renamed p (g (FreeGroup.of i)))).toWord.length = 1)

variable (D : MulAut (FreeGroup (Fin 5)) → ℝ)

/-- Length invariance under inversion and signed changes of basis on both sides. -/
def Invariant : Prop :=
  (∀ g, D g⁻¹ = D g) ∧ ∀ g h, Double g h → D g = D h

private theorem verify_eq (hd : Invariant D) (w : Word) (n h : ℕ) (ok : verify w n h = true) :
    D (evaluate w) = D (evaluate (decode 4 n)) := by
  unfold verify at ok
  split at ok
  · rw [of_decide_eq_true ok]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    have oriented : ∀ b g, D (orient b g) = D g := by
      intro b g
      cases b
      · rfl
      · exact hd.1 g
    have eq := hd.2 _ _ (double_of_matches
      (fun i : Fin 5 => signedDigit (h / 10 ^ i.val))
      (orient (decide (h / 100000 % 2 = 1)) (evaluate w))
      (orient (decide (h / 200000 % 2 = 1)) (evaluate (decode 4 n)))
      (fun _ _ => ok.1 _ _) ok.2)
    rwa [oriented, oriented] at eq

/-- Verify one hint per term. A hint packs the target code above its six
witness digits. A zero witness requires identical words. -/
def check : List (ℤ × Word) → List ℕ → Bool
  | [], [] => true
  | a :: t, h :: hs => verify a.2 (h / 1000000) (h % 1000000) && check t hs
  | _, _ => false

/-- Retain the input coefficients with the corresponding target codes,
stopping when either list ends. -/
def replace (t : List (ℤ × Word)) (h : List ℕ) : List (ℤ × ℕ) :=
  List.zipWith (fun a k => (a.1, k / 1000000)) t h

private theorem replace_value (hd : Invariant D) (t : List (ℤ × Word)) (h : List ℕ)
    (ok : check t h = true) :
    value (fun n => D (evaluate (decode 4 n))) (replace t h) = value (D ∘ evaluate) t := by
  induction t generalizing h with
  | nil => cases h <;> rfl
  | cons a t ih =>
    cases h with
    | nil => contradiction
    | cons k h =>
      rw [check, Bool.and_eq_true] at ok
      have eq := ih h ok.2
      simp only [value, replace, List.zipWith_cons_cons, List.map_cons, List.sum_cons,
        Function.comp_apply] at eq ⊢
      rw [eq, verify_eq D hd _ _ _ ok.1]

/-- For a length invariant under inversion and signed basis changes on
both sides, suppose its difference kernel is symmetric and nonnegative on
finite integer combinations. A verified contraction gives a weighted sum
of representative lengths with nonnegative value. -/
theorem replay (hd : Invariant D) (hs : ∀ x y, kernel D (x, y) = kernel D (y, x))
    (hp : Positive (kernel D)) (rows : List (List ℤ × ℕ)) (h : List ℕ)
    (ok : check (expand (contraction rows)) h = true) :
    0 ≤ value (fun n => D (evaluate (decode 4 n)))
      (collect (replace (expand (contraction rows)) h)) := by
  rw [collect_value, replace_value D hd _ _ ok, expand_value]
  exact contraction_nonneg _ hs hp rows

/-- Twenty-one integer rows with the codes of the base words for the
antisymmetric form on two triples with one shared letter. -/
def rows : List (List ℤ × ℕ) :=
 [([364981, 2685971, 1602248, -5924075, -9456128, -3551017, 28729420, 26227484, -54259912,
     -68842052, -82690209, -117206203, 15392681, -38865495, -98729086, -151142339, -20738173,
     103898553, 141404073, 37789026, 413598682], 6352),
  ([69887, 2353706, -1045949, -2013352, -11948726, 7154548, 1095839, -116863828, -9486225,
     -84913832, 75010878, 45379867, -56421864, -166349244, 239610047, 185277458, 88625442,
     20575437, 70775106, 55310039, -350464547], 5352),
  ([29539, 873723, -5121187, -3550740, -311429, 6539009, -46604472, -120206630, -6580762,
     173589622, -54688895, -154501585, 122313454, 128077280, -65778083, -20464970, 137087484,
     -67800459, -379980637, 45681380, 31535366], 2752),
  ([174033, -37304, 2901483, -2258987, 11227881, 18989167, 20301405, -17725472, 46102102,
     30635647, -136493141, 4868582, 729556, -176704034, 145004044, -9756577, -252556671,
     -250415069, -38557714, -166734990, 102535012], 2152),
  ([4319, 719800, -729847, -3853587, 10025172, 2551181, 67232379, 5039076, -76894650,
     -114978453, 111417427, 167661743, 193468587, 74468414, -55847417, 307583221, 36781778,
     118590799, -197504797, 9974463, 225392295], 2652),
  ([164234, -2036704, 4637179, -2980313, -3856634, -4454172, -108433512, -35569405, 42234220,
     -59311388, 149349020, -31319644, 31149560, 236273342, 180705854, 84443821, -114208944,
     -197524227, 15029328, 49547326, 192711116], 2252),
  ([141796, -723319, 165136, -4575922, -623225, -11195454, -27976764, 75181736, 147160559,
     173085220, -36672370, 72841833, -86689892, -157712541, 79141659, 228177113, 170999298,
     159008874, -84402373, -233799508, 92982299], 1352),
  ([-153236, 1246832, -1510715, -1248506, 970228, -6746240, 49127945, 1671659, -178302924,
     151125843, 158511586, -76446119, -256732015, 4186277, 46628404, 110563002, -225860022,
     -170595347, 12628301, -52071916, 154489859], 6316),
  ([-398780, -1329986, -722665, -1763430, -14500579, 6081081, 37911251, 71010747, 7801013,
     -26252821, 17193235, 72772194, 79558648, -103272036, 68139489, -95718197, 135436006,
     -287832943, -195062721, -55049023, 304312004], 316),
  ([-227035, 1447934, -4672672, -2835509, 6509292, 6208842, -86774956, 118548429, -53883294,
     -5099865, 9419511, -76719884, 103550692, 40673929, 258396762, -66900047, 26190552,
     149089839, 312511801, -55385291, 22211537], 5316),
  ([-95020, -2846057, 2575987, -6145331, -2717815, 9465079, 54836770, -8242120, -21258875,
     42474468, 84332665, -171861164, 64070081, 21103645, -181428382, 66653241, 42349382,
     78396006, 318391403, -241265495, -281181664], 2716),
  ([-334416, 2857836, 7834329, -2195237, 8310213, -2219766, -31698621, -11790301, 52535280,
     -66715261, 66923989, -117106458, -97617740, -41199882, -47273161, -90088291, 199920926,
     639375, -223595029, -82982388, -56077177], 2616),
  ([-172015, -137007, 498851, -3745414, -3871888, 2823549, 31079309, -55294235, 12382337,
     -3677312, -112823621, 189311932, -152951442, 258584072, 104982350, -171005833, -154089867,
     299130998, -116036620, -272847422, -29501970], 2216),
  ([-41957, 1378420, -3468935, -4763683, 5399541, -3188610, 17120287, -40071479, 164919956,
     12572751, 53212371, 182307628, -59856470, 74618566, -138014910, -106238896, 77618241,
     -312851537, 376860795, 136128268, -13167278], 1316),
  ([-195518, 427481, 1999950, -764234, -418087, -10358186, 72437886, -46518890, 123892841,
     105399679, 57804901, -56509205, 248544482, -79592363, 153040569, -83195051, -259866751,
     162987232, 18092819, 304384800, -8423519], 7613),
  ([167929, 972240, 695684, -2951499, -3892431, 5435872, -57438077, 115188390, -29295057,
     62901560, 166765677, 148412087, 48771212, -56626601, -151503316, -156323354, -213312925,
     8154252, -264186199, 85319190, -371476693], 5713),
  ([107416, 1602112, 157095, -319386, -1940414, -7808337, 81572335, 110010591, 34398233,
     -30341356, -124403677, -100331368, 72073938, 227391137, 117756101, 99682736, 8825933,
     -271156795, -116301548, -126601400, -393561346], 5213),
  ([-73490, 1199301, 5299373, 1059176, -1983244, -6584586, -43790761, -48172273, -175753168,
     135571245, -121803395, 189163457, 203273192, -5389918, -21741507, 20849178, 78448935,
     -127654007, 228704085, -171370973, -51600499], 2613),
  ([-195630, 1447921, -3100256, 1478757, -4774814, -5162058, -63299030, -30086484, 97019481,
     -94850473, -24396313, -51740716, 85816009, -64379821, -197797233, 158054668, -325388008,
     -33521073, 8943133, -449687357, 48486544], 1613),
  ([11388, -2379066, -3066492, -5701544, 6458970, -17717771, -12981481, -48594758, -116541433,
     -128636884, -59057818, -9296984, 16404011, -179040074, 57375345, -165931990, -18889504,
     -91260802, -138128399, -61773081, -207700697], 52),
  ([-262231, -478515, 1325538, -4072635, -2182237, 1812674, -45680908, 34964336, -23487193,
     -21442974, -231133766, -2723753, -97797977, 3359219, -111766315, 242142649, -133456536,
     2871811, 5007986, 535792020, -72428748], 16)]

/-- Target codes and signed changes of basis, in triangular expansion order. -/
def hints : List ℕ :=
  [4351857076985, 85545768000000, 4355758067985, 55545768000000, 4355722026985, 49545768000000,
   46045768000000, 41545768000000, 41045768000000, 46545768000000, 4355727026985, 44545768000000,
   4351852371985, 35545768000000, 85315768000000, 85365768000000, 55315768000000, 5365768000000,
   5315768000000, 55365768000000, 49315768000000, 49365768000000, 41315768000000, 46365768000000,
   44315768000000, 44365768000000, 35315768000000, 35365768000000, 91355768000000,
   96355768000000, 4355718071985, 59355768000000, 4355768000000, 54355768000000, 41355768000000,
   46355768000000, 31355768000000, 36355768000000, 41857248760, 541118242306, 315768000000,
   365768000000, 5045758000000, 55545758000000, 49045758000000, 49545758000000, 46045758000000,
   41545758000000, 41045758000000, 46545758000000, 44045758000000, 44545758000000, 9355758193670,
   35545758000000, 85315758000000, 85365758000000, 55315758000000, 5365758000000, 5315758000000,
   55365758000000, 49315758000000, 49365758000000, 41315758000000, 46365758000000,
   44315758000000, 44365758000000, 35315758000000, 35365758000000, 91355758000000,
   96355758000000, 9355758000000, 59355758000000, 4355758000000, 54355758000000, 41355758000000,
   46355758000000, 31355758000000, 36355758000000, 45758000000, 545758000000, 315758000000,
   365758000000, 49045722000000, 49545722000000, 46045722000000, 41545722000000, 41045722000000,
   46545722000000, 44045722000000, 44545722000000, 9355722193260, 35545722000000, 85315722000000,
   85365722000000, 55315722000000, 5365722000000, 5315722000000, 55365722000000, 49315722000000,
   49365722000000, 41315722000000, 46365722000000, 44315722000000, 44365722000000,
   35315722000000, 35365722000000, 91355722000000, 96355722000000, 9355722000000, 59355722000000,
   4355722000000, 54355722000000, 41355722000000, 46355722000000, 31355722000000, 36355722000000,
   45722000000, 361118242306, 315722000000, 361127242306, 41045721046285, 41545726000000,
   41045726000000, 46545726000000, 44045726000000, 44545726000000, 35045726000000,
   35545726000000, 85315726000000, 85365726000000, 55315726000000, 5365726000000, 5315726000000,
   55365726000000, 49315726000000, 49365726000000, 41315726000000, 46365726000000,
   44315726000000, 44365726000000, 35315726000000, 35365726000000, 91355726000000,
   96355726000000, 9355726000000, 59355726000000, 4355726000000, 54355726000000, 41355726000000,
   46355726000000, 31355726000000, 36355726000000, 45721346285, 315758142360, 315726000000,
   315721142360, 41045721000000, 46545721000000, 44045721000000, 44545721000000, 35045721000000,
   35545721000000, 85315721000000, 85365721000000, 55315721000000, 5365721000000, 5315721000000,
   55365721000000, 49315721000000, 49365721000000, 41315721000000, 46365721000000,
   44315721000000, 44365721000000, 35315721000000, 35365721000000, 91355721000000,
   96355721000000, 9355721000000, 59355721000000, 4355721000000, 54355721000000, 41355721000000,
   46355721000000, 31355721000000, 36355721000000, 45721000000, 365758142360, 315721000000,
   365721000000, 44045727000000, 44545727000000, 9355727193260, 35545727000000, 85315727000000,
   85365727000000, 55315727000000, 5365727000000, 5315727000000, 55365727000000, 49315727000000,
   49365727000000, 41315727000000, 46365727000000, 44315727000000, 44365727000000,
   35315727000000, 35365727000000, 91355727000000, 96355727000000, 9355727000000, 59355727000000,
   4355727000000, 54355727000000, 41355727000000, 46355727000000, 31355727000000, 36355727000000,
   45727000000, 311118242306, 311122242306, 311127242306, 9351852071935, 35545718000000,
   85315718000000, 85365718000000, 55315718000000, 5365718000000, 5315718000000, 55365718000000,
   49315718000000, 49365718000000, 41315718000000, 46365718000000, 44315718000000,
   44365718000000, 35315718000000, 35365718000000, 91355718000000, 96355718000000, 9355718000000,
   59355718000000, 4355718000000, 54355718000000, 41355718000000, 46355718000000, 31355718000000,
   36355718000000, 41168242306, 41118242306, 41122242306, 41127242306, 85311168000000,
   85361168000000, 55311168000000, 5361168000000, 5311168000000, 55361168000000, 41351168234715,
   46351168234715, 41311168000000, 46361168000000, 44311168000000, 44361168000000,
   31351168293715, 35361168000000, 44311168184715, 44361168184715, 9351168000000, 59351168000000,
   4351168000000, 54351168000000, 41351168000000, 46351168000000, 31351168000000, 35361168193715,
   41168000000, 41857347856, 45727042856, 45722042856, 55311108000000, 5361108000000,
   5311108000000, 55361108000000, 49311108000000, 49361108000000, 41311108000000, 46361108000000,
   44311108000000, 44361108000000, 35311108000000, 35361108000000, 91351108000000,
   96351108000000, 9351108000000, 59351108000000, 4351108000000, 54351108000000, 41351108000000,
   46351108000000, 31351108000000, 36351108000000, 41108000000, 541108000000, 311108000000,
   361108000000, 5311158000000, 5361108041235, 49311158000000, 49361158000000, 41311158000000,
   46361158000000, 44311158000000, 44361158000000, 35311158000000, 35361158000000,
   91351158000000, 96351158000000, 9351158000000, 59351158000000, 4351158000000, 54351158000000,
   41351158000000, 46351158000000, 31351158000000, 36351158000000, 41158000000, 41108142315,
   41121242315, 361108041235, 41351821012340, 46351821012345, 41311122000000, 46351121321345,
   41351871317340, 44361122000000, 31351821193125, 35361122000000, 41351127362340,
   46351127362345, 9351122000000, 59351122000000, 4351122000000, 54351122000000, 41351122000000,
   46351122000000, 31351122000000, 36351122000000, 41122000000, 315768142351, 311122000000,
   315722142351, 41311121000000, 46361121000000, 44311121000000, 44361121000000, 31351121293215,
   35361121000000, 44311121184215, 44361121184215, 9351121000000, 59351121000000, 4351121000000,
   54351121000000, 41311122312430, 46351121000000, 31351121000000, 35361121193215, 41121000000,
   311108142315, 311121000000, 361121000000, 44311127000000, 44361127000000, 31351871193175,
   35361127000000, 91351127000000, 96351127000000, 9351127000000, 59351127000000, 4351127000000,
   54351127000000, 41351127000000, 46351127000000, 31351127000000, 36351127000000, 41127000000,
   365768142351, 311127000000, 361127000000, 31351811071930, 35361118000000, 31351127362930,
   36351127362935, 9351118000000, 59351118000000, 4351118000000, 54351118000000, 31351122312930,
   36351122312935, 31351118000000, 36351118000000, 41118000000, 541118000000, 311118000000,
   361118000000, 44311127062840, 44361127062845, 9351871000000, 59351871000000, 4351871000000,
   54351871000000, 41351871000000, 44361122312845, 31351871000000, 35361127293625, 41871000000,
   361857347036, 311127243625, 361127243625, 9351852000000, 59351852000000, 4351852000000,
   54351852000000, 41351852000000, 46351852000000, 31351852000000, 36351852000000, 41168347806,
   41811347806, 41821041807, 41871341802, 4351857000000, 54351857000000, 41351857000000,
   46351857000000, 31351857000000, 36351857000000, 41857000000, 541811347856, 311857000000,
   361857000000, 41351821000000, 46351821000000, 31351821000000, 35361122293125, 41821000000,
   311857047536, 311122243125, 315722042536, 31351811000000, 35361118071935, 41811000000,
   541811000000, 311118243715, 361118243715, 457000000, 5457000000, 3157000000, 3657000000,
   3111000000, 3611000000]

/-- Collected coefficients of the twenty-one-row contraction. -/
def coefficients : List (ℤ × ℕ) :=
  collect (replace (expand (contraction rows)) hints)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
-- Check all 462 terms of the triangular expansion, including the signed basis changes.
private theorem checked : check (expand (contraction rows)) hints = true := by decide +kernel

/-- If the length is invariant under inversion and signed changes of basis,
and its difference kernel is symmetric and nonnegative on every finite list
with integer weights, this explicit sum of word lengths is nonnegative. -/
theorem coefficients_nonneg (hd : Invariant D) (hs : ∀ x y, kernel D (x, y) = kernel D (y, x))
    (hp : Positive (kernel D)) :
    0 ≤ value (fun n => D (evaluate (decode 4 n))) coefficients :=
  replay D hd hs hp rows hints checked

end Odd

end MathlibExt.NielsenLengths
