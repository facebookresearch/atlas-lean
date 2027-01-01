# Resolvent Kernel variational

For positive semidefinite complex matrices $\rho,\sigma$ on a finite index type and real
$t > 0$, write

$$
R_t(\rho,\sigma) = \sup_X \Big( 2\operatorname{Re}\operatorname{Tr}(X^*\rho) -
\operatorname{Re}\operatorname{Tr}(X^*\sigma X) -
t\operatorname{Re}\operatorname{Tr}(X^*X\rho) \Big)
$$

for the resolvent kernel `resolventKernel ρ σ t`, the supremum of the resolvent objective over
all square complex matrices $X$ of the same shape. The supremum is attained, also for
singular $\sigma$.

Let $A = L_\sigma + tR_\rho$ be the operator $X \mapsto \sigma X + tX\rho$
(`resolventOperator ρ σ t`), with the Hilbert–Schmidt inner product $\operatorname{Tr}(Y^*Z)$
on matrices and $\langle x,y\rangle = x^*y$ on vectors. For any orthonormal eigenbases
$\rho u_j = \lambda_j u_j$ and $\sigma v_i = \mu_i v_i$, the matrices $E_{ij} = v_iu_j^*$ form a
Hilbert–Schmidt orthonormal basis with $A(E_{ij}) = (\mu_i + t\lambda_j)E_{ij}$. The coefficient
of $\rho$ along $E_{ij}$ is

$$
c_{ij} = \operatorname{Tr}(E_{ij}^*\rho) = \lambda_j\langle v_i,u_j\rangle,
$$

it vanishes when $\mu_i + t\lambda_j = 0$, and

$$
R_t(\rho,\sigma) = \sum_j\sum_i \frac{|c_{ij}|^2}{\mu_i + t\lambda_j} =
\sum_j\sum_i \frac{\lambda_j^2\,|\langle u_j,v_i\rangle|^2}{\mu_i + t\lambda_j},
$$

with every zero-denominator term read as zero. When $\sigma$ is positive definite, $A$ is
invertible, the supremum is attained at $X = A^{-1}(\rho)$, and
$R_t(\rho,\sigma) = \operatorname{Tr}(\rho A^{-1}(\rho))$.

The finite index type expresses the finite-dimensional matrix setting of the source;
no trace normalization or nonemptiness of the index type is required.

## Sources

- M. B. Ruskai, "Another short and elementary proof of strong subadditivity of quantum entropy", Reports on Mathematical Physics 60(1):1–12 (2007), Section 2.1, Section 2.2, statement (II), and Section 2.4, equations (16)–(17). These sections give the left and right multiplication operators, the inverse quadratic form and the completion of the square. They do not give the singular-case attainment and double-sum formula in the eigenbasis form stated here.
