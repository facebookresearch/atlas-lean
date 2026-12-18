import MathlibExt.Algebra.Module.CoefficientComparisonShortExact

/-!
# Original coefficient comparison squares on quotient sequences

Fix two original readout squares \(r_i f_{i,0}=f_{i,1}\), for `i = 0, 1`, over an
arbitrary ring. A coefficient map \(\tau:A_0\to A_1\) and observation maps \(\beta,\gamma\)
satisfy the actual squares \(f_{1,0}\tau=\beta f_{0,0}\) and
\(f_{1,1}\tau=\gamma f_{0,1}\). All six module carrier universes remain independent.

The squares earn the two original kernel containments. Native quotient maps give
\(q_0,q_1\), and original representatives prove \(\pi_1q_0=q_1\pi_0\).
Restricting `q₀` gives the actual map on the two lost coefficient kernels. Its subtype
readout is the original coefficient map, rather than an assumed kernel comparison.

Source: native linear-map composition, `Submodule.mapQ`, and original quotient representatives.
-/

noncomputable section

namespace LinearMap

universe uR uA uA' uB uB' uC uC'

variable {R : Type uR} [Ring R]
  {A : Type uA} [AddCommGroup A] [Module R A]
  {A' : Type uA'} [AddCommGroup A'] [Module R A']
  {B : Type uB} [AddCommGroup B] [Module R B]
  {B' : Type uB'} [AddCommGroup B'] [Module R B']

/-- The actual observation square earns kernel transport:
\(\ker f\le\tau^{-1}(\ker f')\). Source: linearity and the given original square. -/
theorem coefficientObservationKernel_le (f : A →ₗ[R] B) (f' : A' →ₗ[R] B')
    (τ : A →ₗ[R] A') (β : B →ₗ[R] B') (h : f'.comp τ = β.comp f) :
    f.ker ≤ f'.ker.comap τ := by
  intro a ha
  change f' (τ a) = 0
  rw [← LinearMap.comp_apply, h]
  change β (f a) = 0
  change f a = 0 at ha
  rw [ha, map_zero]

/-- The original coefficient map on the observation quotients,
\(A/\ker f\to A'/\ker f'\). Source: native `Submodule.mapQ` and the earned containment. -/
def coefficientObservationQuotientMap (f : A →ₗ[R] B) (f' : A' →ₗ[R] B')
    (τ : A →ₗ[R] A') (β : B →ₗ[R] B') (h : f'.comp τ = β.comp f) :
    A ⧸ f.ker →ₗ[R] A' ⧸ f'.ker :=
  f.ker.mapQ f'.ker τ (coefficientObservationKernel_le f f' τ β h)

/-- The quotient map keeps the literal original coefficient:
\(q([a])=[\tau(a)]\). Source: native `Submodule.mapQ_apply`. -/
theorem coefficientObservationQuotientMap_mk (f : A →ₗ[R] B) (f' : A' →ₗ[R] B')
    (τ : A →ₗ[R] A') (β : B →ₗ[R] B') (h : f'.comp τ = β.comp f) (a : A) :
    coefficientObservationQuotientMap f f' τ β h (f.ker.mkQ a) = f'.ker.mkQ (τ a) := rfl

/-- Different observation maps realizing the same original coefficient square induce
the same quotient map. Source: the fixed original quotient representative map. -/
theorem coefficientObservationQuotientMap_independent (f : A →ₗ[R] B) (f' : A' →ₗ[R] B')
    (τ : A →ₗ[R] A') (β β' : B →ₗ[R] B')
    (h : f'.comp τ = β.comp f) (h' : f'.comp τ = β'.comp f) :
    coefficientObservationQuotientMap f f' τ β h =
      coefficientObservationQuotientMap f f' τ β' h' := rfl

section TwoReadouts

variable {C : Type uC} [AddCommGroup C] [Module R C]
  {C' : Type uC'} [AddCommGroup C'] [Module R C']
  (f₀ : A →ₗ[R] B) (f₁ : A →ₗ[R] C) (r : B →ₗ[R] C) (hr : r.comp f₀ = f₁)
  (f₀' : A' →ₗ[R] B') (f₁' : A' →ₗ[R] C') (r' : B' →ₗ[R] C') (hr' : r'.comp f₀' = f₁')
  (τ : A →ₗ[R] A') (β : B →ₗ[R] B') (γ : C →ₗ[R] C')
  (h₀ : f₀'.comp τ = β.comp f₀) (h₁ : f₁'.comp τ = γ.comp f₁)

local notation "π₀" => (coefficientComparisonProjection f₀ f₁ r hr)
local notation "π₁" => (coefficientComparisonProjection f₀' f₁' r' hr')
local notation "q₀" => (coefficientObservationQuotientMap f₀ f₀' τ β h₀)
local notation "q₁" => (coefficientObservationQuotientMap f₁ f₁' τ γ h₁)

/-- The actual quotient comparison square commutes:
\(\pi_1\circ q_0=q_1\circ\pi_0\). Source: the same original representative \(\tau(a)\). -/
theorem coefficientComparisonProjection_naturality : π₁.comp q₀ = q₁.comp π₀ := by
  apply LinearMap.ext
  rintro ⟨a⟩
  rfl

/-- The actual coefficient map on the two lost kernels:
\(\ker\pi_0\to\ker\pi_1\), with underlying map `q₀`. Source: the earned quotient square. -/
def coefficientComparisonKernelMap : π₀.ker →ₗ[R] π₁.ker where
  toFun a := ⟨q₀ a, by
    change π₁ (q₀ a) = 0
    have hc := congrArg (fun f => f a)
      (coefficientComparisonProjection_naturality f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁)
    change π₁ (q₀ a) = q₁ (π₀ a) at hc
    rw [hc, a.property, map_zero]⟩
  map_add' a b := Subtype.ext (q₀.map_add a b)
  map_smul' c a := Subtype.ext (q₀.map_smul c a)

/-- The lost-kernel map has the literal original coefficient quotient map as its readout:
\(\iota_1\circ k=q_0\circ\iota_0\). Source: the native subtype inclusion. -/
theorem coefficientComparisonKernelMap_subtype :
    π₁.ker.subtype.comp
        (coefficientComparisonKernelMap f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁) =
      q₀.comp π₀.ker.subtype := by
  ext a
  rfl

end TwoReadouts

end LinearMap
