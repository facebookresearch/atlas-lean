# Left Unit Raw is Iso

Under `TensorCriteria C`, the localized left unit comparison is invertible at every
`X : C`. The proof of `leftUnitOriginal_weak` takes a witness from `TensorCriteria.unitWitness`
and transfers it to `d.q.app (𝟙_ C)` using `WeakUnitWitness.withReplacement`.
