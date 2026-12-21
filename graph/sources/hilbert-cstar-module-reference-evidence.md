# Hilbert C-star module and modular reference scope

The table records which mathematical clauses the references settle. The
right-module pairing is conjugate-linear in its first variable and linear in
its second variable. Statements keep that convention throughout.

| Mathematical clauses | Reference and scope |
| --- | --- |
| Specified norm, definite positive pairing and coefficient action of a pre-Hilbert module; completeness is separate | Mathlib CStarModule. For right B-modules its coefficient algebra is Bᵐᵒᵖ. |
| Right-module axioms for arbitrary nonunital coefficient algebras and the norm $\sqrt{\|\langle x,x\rangle\|}$ | E. C. Lance, Hilbert C*-Modules: A Toolkit for Operator Algebraists, Cambridge University Press, 1995, Modules and mappings. |
| CP-induced B-valued tensor form, its radical quotient/completion, and left action | Lance, The KSGNS construction. The CP map need not be multiplicative. Taking the first module to be $A$ gives $\langle a\otimes x,b\otimes y\rangle=\langle x,\Phi(a^*b)y\rangle$. |
| Adjointable vacuum map and compression identity | Lance, The KSGNS construction. A unital source algebra makes strictness automatic, without requiring Phi to be unital. On the dense tensor image, $V^*\kappa(a\otimes x)=\Phi(a)x$, with $w\kappa(a\otimes x)=\Phi(a)x$ and $V=w^*$. |
| V*V=Phi(1), its norm and the isometry for unital Phi | The compression identity at $1$ gives $V^*V=\Phi(1)$, so the C-star norm identity gives $\|V\|^2=\|\Phi(1)\|$. If $\Phi(1)=I$, $V$ is an isometry. |
| Faithful normal semifinite weights, closable Tomita map and modular polar identities | A. Connes, Noncommutative Geometry, Academic Press, 1994, Chapter V §3, “The Algebraic Framework for Noncommutative Integration and the Theory of Weights”, Definitions 1, 6 and 8 and Theorem 7, pp. 472–475. The pairing there is first-variable linear $\phi(y^*x)$; swapping the two variables gives the second-variable-linear convention used here. |

## Lance CP construction locators

The three CP pages use a unital complex C-star algebra $A$, a possibly
nonunital complex C-star algebra $B$, a complete right Hilbert $B$-module
$E$ with its specified norm, and a completely positive complex-linear map
$\Phi:A\to\mathcal L_B(E)$. Lance's first module is taken to be the
self-module $A$, his second module $F$ is this $E$, and $\rho$ is $\Phi$.
No finite-dimensionality, fullness, nonzero-module, unit in $B$, or
sigma-unitality premise is added.

The locator is Chapter 5, “The KSGNS construction”, in the 1995 Cambridge
edition (LMS Lecture Note Series 210). That chapter begins on printed page
45. The references below name the discussion preceding Theorem 5.6 and
Theorem 5.6 itself; no individual theorem page is assigned.

| Page and clauses | Literal construction and source locator |
| --- | --- |
| [CP tensor form](../roadmap/Analysis/operator-algebras/completely-positive-maps-and-kraus-families/completely-positive-maps/cp-induced-module-tensor-form.md): sesquilinearity, right action, Hermitian positivity and finite Gram sum | The discussion defining $E\otimes_\rho F$ gives $\langle x_1\otimes y_1,x_2\otimes y_2\rangle=\langle y_1,\rho(\langle x_1,x_2\rangle)y_2\rangle$. It states that this is a semi-inner-product $B$-module even though $\rho$ need not be multiplicative. Taking the first module to be $A$ gives the page's formula and its finite-sum expansion. |
| [CP completion](../roadmap/Analysis/operator-algebras/completely-positive-maps-and-kraus-families/completely-positive-maps/cp-correspondence-completion.md): radical, coefficient-inner-product norm, completion, dense map and left representation | The same discussion defines $N_\rho=\{z:\langle z,z\rangle=0\}$ and the completion of the quotient. The norm is the Chapter 1 inner-product-module norm. It defines $\rho_*(t)(x\mathbin{\dot\otimes}y)=tx\mathbin{\dot\otimes}y$, an adjointable unital star representation. The estimate (4.6), explicitly reused there for $\rho$, gives the contractive left action. Theorem 5.6 supplies the compression representation and dense span. |
| [CP vacuum map](../roadmap/Analysis/operator-algebras/completely-positive-maps-and-kraus-families/completely-positive-maps/adjointable-cp-vacuum-map.md): vacuum value, adjoint formula and compression | The discussion states that strictness is automatic when $A$ is unital. It constructs $w(a\mathbin{\dot\otimes}x)=\rho(a)x$, $v_i(x)=e_i\mathbin{\dot\otimes}x$, and $v=w^*$. The constant approximate unit $e_i=1_A$ therefore gives $Vx=\kappa(1\otimes x)$ and $V^*\kappa(a\otimes x)=\Phi(a)x$. Theorem 5.6(i), equation (5.5), gives $\Phi(a)=V^*\pi(a)V$. |

The exact norm equality is a unital deduction: the constructed representation
is unital, so compression at $1_A$ gives $V^*V=\Phi(1_A)$, and the C-star
norm law gives $\|V\|^2=\|\Phi(1_A)\|$. It is not presented as a separate
verbatim clause of Theorem 5.6. When $\Phi$ is unital this gives $V^*V=I$;
the isometry consequence is also stated in the discussion following
Corollary 5.7. The paragraph following Theorem 5.6 identifies $B=\mathbb C$
with the Hilbert-space Stinespring construction. The inputs' norms are
retained; the new quotient norm is the one defined by the CP form.

## Mathematical pages

- [Norm-compatible C-star modules](../roadmap/Analysis/operator-algebras/representations-and-states/gns-construction/hilbert-cstar-modules-and-weights/norm-compatible-right-cstar-modules.md)
- [CP tensor form](../roadmap/Analysis/operator-algebras/completely-positive-maps-and-kraus-families/completely-positive-maps/cp-induced-module-tensor-form.md)
- [CP correspondence completion](../roadmap/Analysis/operator-algebras/completely-positive-maps-and-kraus-families/completely-positive-maps/cp-correspondence-completion.md)
- [Adjointable vacuum map](../roadmap/Analysis/operator-algebras/completely-positive-maps-and-kraus-families/completely-positive-maps/adjointable-cp-vacuum-map.md)
- [Modular data](../roadmap/Analysis/operator-algebras/representations-and-states/gns-construction/hilbert-cstar-modules-and-weights/normal-semifinite-weight-modular-data.md)

## References

- E. C. Lance, *Hilbert C*-Modules: A Toolkit for Operator Algebraists*, Cambridge University Press, 1995.
- A. Connes, *Noncommutative Geometry*, Academic Press, 1994, Chapter V §3, “The Algebraic Framework for Noncommutative Integration and the Theory of Weights”, Definitions 1, 6 and 8 and Theorem 7, pp. 472–475.
- Mathlib, [CStarModule](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/CStarAlgebra/Module/Defs.lean).
