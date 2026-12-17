# Smeared triad action at an interior transverse puncture

Let $S\subset\Sigma$ be an embedded analytic surface in a real-analytic three-manifold. Use adapted coordinates $(x^1,x^2,x^3)$ in which a patch of $S$ is $x^3=0$, and let $f$ be a smooth function compactly supported in that patch. Let $\Gamma$ be a finite analytic graph with ordered oriented edges $e_1,\ldots,e_n$, and let $\Psi$ be smooth cylindrical over $\Gamma$ with defining function $\psi$. Suppose $\Gamma$ meets the support of $f$ only at a point $p$ in the interior of $e_k$, where $1\le k\le n$, and $e_k$ is transverse to $S$ at $p$. Write $e_k=e_+\circ e_-$, where $e_-$ ends at $p$ and $e_+$ begins there. Let $\varepsilon=+1$ if $x^3$ increases along the oriented edge at $p$ and $\varepsilon=-1$ if it decreases.

Choose a basis $\tau_1,\tau_2,\tau_3$ of $\mathfrak{su}(2)$ with $-2\operatorname{tr}(\tau_i\tau_j)=\delta_{ij}$. Write the smooth connection $A$ in a fixed trivialization as $A=\sum_{a,i=1}^3 A_a^i\tau_i\,dx^a$ in these coordinates. Use $h_e(A)=\mathcal P\exp(-\int_e A)$ with later parameter values acting on the left, so $h_{e_2\circ e_1}(A)=h_{e_2}(A)h_{e_1}(A)$ when $e_2$ follows $e_1$. For smooth $A$, set $g_I=h_{e_I}(A)$ for $1\le I\le n$, $g_\pm=h_{e_\pm}(A)$, and $\Psi_{\mathrm{sm}}(A)=\psi(g_1,\ldots,g_n)$. Let $C$ be the coefficient in the canonical bracket $\{A^i_a(x),\tilde E^b_j(y)\}=C\,\delta_a^b\delta^i_j\delta^3(x-y)$, and let $\hbar$ be the reduced Planck constant. For $1\le i\le3$, let $\widehat E_i(f)$ denote the smearing of $-\mathrm{i}C\hbar\,\delta/\delta A^i_3$ against $f$ using $dx^1dx^2$ on $S$. On smooth connections,

$$
(\widehat E_i(f)\Psi_{\mathrm{sm}})(A)=\mathrm{i}C\hbar\,\varepsilon f(p)\left.\frac{d}{dt}\right|_{t=0}\psi\bigl(g_1,\ldots,g_{k-1},g_+\exp(t\tau_i)g_-,g_{k+1},\ldots,g_n\bigr).
$$

Replacing these smooth holonomies on the right by $g_I=\bar A(e_I)$ and $g_\pm=\bar A(e_\pm)$ defines the smooth cylindrical extension of the resulting function to generalized connections on the graph subdivided at $p$. The puncture acts by an infinitesimal $SU(2)$ translation between the two segment holonomies.

## Depends on

- [Ashtekar self-dual connection variables](ashtekar-self-dual-connection.md)
- [Smooth cylindrical functions of edge holonomies](cylindrical-holonomy-functions.md)

## Proof depends on

None.

## Sources

- A. Ashtekar and J. Lewandowski, "Quantum theory of geometry: I. Area operators", Classical and Quantum Gravity 14 (1997), A55–A81; arXiv:gr-qc/9602046v2; doi:10.1088/0264-9381/14/1A/006; Eq. (2.1) and Sec. III, Eqs. (3.4)–(3.6), with the signed transverse contribution obtained by integrating Eq. (3.6).
