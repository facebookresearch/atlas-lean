# Oesterlé's 2-adic consequences, in general

Let $D < 0$ be a fundamental discriminant and
$C$ a real number with $\vartheta(|D|) \log |D| \le C\, h(D)$ (Oesterlé's Théorème 1 at $D$, as in
`log_le_of_padicValNat_le`). If $h(D) \equiv 2^k \pmod{2^{k+1}}$, that is $v_2(h(D)) = k$, then

$$\log |D| \le \mathrm{tableBound}(k)^{-1}\, C\, h(D).$$

For $k = 0, 1, 2, 3$ the constants are $1, 4, 12, 36$
(`MetaMathlibExt.oesterle_log_le_of_class_number_mod`), and $6 \cdot 2^k$ for $k \ge 4$.

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki exp. 631, Astérisque 121–122 (1985), 309–323, pp. 310–311, which lists the cases $k \le 3$ and ends with « etc... ».
