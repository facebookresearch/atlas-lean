# Restricted Module

For an internal ring map `i : R ⟶ A` and an `A`-module structure on `X`, the `R`-module with
carrier `X`, the additive group of `X` and the action `r • x = (r ≫ i) • x` of
`ModuleObj.scalarRestriction i X`; its carrier is `X` up to reducible unfolding. It is the module
`(restrictScalars i).obj ⟨X⟩` (`restrictedModule_eq`).
