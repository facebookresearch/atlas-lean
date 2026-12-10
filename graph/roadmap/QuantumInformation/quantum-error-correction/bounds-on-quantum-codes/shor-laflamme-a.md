# Shor Laflamme A

The homogeneous trace-normalized Shor–Laflamme $A$ enumerator (product of traces):

$$A(x,y) = \frac{1}{\operatorname{Tr} O_1 \operatorname{Tr} O_2} \sum_{p} x^{n-\mathrm{wt}(p)}
y^{\mathrm{wt}(p)} \operatorname{Tr}(\sigma_p O_1) \operatorname{Tr}(\sigma_p^\dagger O_2),$$

the sum over Pauli labels $p \in (\mathbb{Z}/2)^n \times (\mathbb{Z}/2)^n$, where $\sigma_p$ is
`hermPauli` evaluated at $p = (p_1, p_2)$, $\sigma_p^\dagger$ its conjugate transpose and
$\mathrm{wt}(p)$ is `pauliWeight` evaluated at $p$. Its value is $0$ when
$\operatorname{Tr} O_1 \operatorname{Tr} O_2 = 0$.
