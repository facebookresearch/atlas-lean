# The finite places of a finite extension and the size of an element

**The finite places of a finite extension and the size of an element**, at one place. Let
`L/K` be a finite extension of number fields, `v` a finite place of `K` and
`x ∈ K`. Then
`∑_{w ∣ v} log max(1, ‖x‖_w) = [L : K] log max(1, ‖x‖_v)`,
the sum running over the finite places `w` of `L` above `v` (those with
`𝔭_w ∩ 𝓞 K = 𝔭_v`), where `‖x‖_v = Nv ^ (-ord_v x)`, `‖0‖_v = 0`
(`NumberField.HeightOneSpectrum.adicAbv`).

The normalization of `‖·‖_v` is that of P. Deligne, "Preuve des conjectures de Tate et de
Shafarevitch [d'après G. Faltings]", Séminaire Bourbaki, exposé 616, Astérisque 121–122 (1985),
25–41, §1.1, p. 26. The identity follows from `w(x) = e(w ∣ v) v(x)`, `Nw = Nv ^ f(w ∣ v)` and
`∑_{w ∣ v} e(w ∣ v) f(w ∣ v) = [L : K]`.
