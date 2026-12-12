# The finite places of a finite extension and the size of an element

**The finite places of a finite extension and the size of an element**, summed over all
places. Let `L/K` be a finite extension of number fields and `x ∈ K`. Then
`∑_w log max(1, ‖x‖_w) = [L : K] ∑_v log max(1, ‖x‖_v)`,
the sums running over all finite places `w` of `L` and `v` of `K` (as finite sums: only finitely
many terms are nonzero), with `‖x‖_v = Nv ^ (-ord_v x)`, `‖0‖_v = 0`
(`NumberField.HeightOneSpectrum.adicAbv`).

The normalization of `‖·‖_v` is that of P. Deligne, Séminaire Bourbaki, exposé 616, Astérisque
121–122 (1985), §1.1, p. 26. Each finite place of `L` lies above exactly one finite place of `K`,
and `NumberField.sum_log_max_one_adicAbv_liesOver` sums the places above each.
