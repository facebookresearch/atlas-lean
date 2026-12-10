# An almost complex structure makes `V` a complex vector space

**An almost complex structure makes `V` a complex vector space**, with
`(a + b i) • v = a • v + b • J v`: the module structure pulled back along `J.toAlgHom`. This is a
`def`, not an instance. Under `letI := J.complexModule`, results that need the complex structure
to extend the real one (`IsScalarTower ℝ ℂ V`) need `J.isScalarTower` as well.
