# Right Unit Raw is Iso

Under `TensorCriteria C`, the localized right unit comparison is invertible at every
`X : C`. The proof of `rightUnitOriginal_weak` takes a witness from `TensorCriteria.unitWitness`
and transfers it to `d.q.app (𝟙_ C)` using `WeakUnitWitness.withReplacement`.
