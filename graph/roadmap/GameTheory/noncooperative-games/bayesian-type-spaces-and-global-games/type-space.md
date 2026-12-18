# Type space

For a compact Hausdorff space $X$, $\Delta(X)$ denotes the set of regular Borel probability measures on $X$ with the weak-$\ast$ topology; it is again a compact Hausdorff space. For a continuous map $f\colon X\to Y$, $f_{\ast}\colon\Delta(X)\to\Delta(Y)$ denotes the image measure map.

Let $N=\lbrace 1,\dots,n\rbrace$ be a finite set of players and $\Theta$ a compact Hausdorff space of states of nature. A type space over $\Theta$ is a family $(T_i,\beta_i)_{i\in N}$ of compact Hausdorff spaces $T_i$ and continuous maps $\beta_i\colon T_i\to\Delta(\Theta\times T_{-i})$, where $T_{-i}=\prod_{j\ne i}T_j$; $\beta_i(t_i)$ is the belief of type $t_i$ about the state and the other players' types.

A morphism from a type space $(T_i,\beta_i)_{i\in N}$ to a type space $(T'_i,\beta'_i)_{i\in N}$ over $\Theta$ is a family of continuous maps $\varphi_i\colon T_i\to T'_i$ with $\beta'_i(\varphi_i(t_i))=(\mathrm{id}_{\Theta}\times\varphi_{-i})_{\ast}\beta_i(t_i)$ for all $i$ and $t_i$, where $\varphi_{-i}=\prod_{j\ne i}\varphi_j$.

## Sources

- Jean-François Mertens and Shmuel Zamir, "Formulation of Bayesian analysis for games with incomplete information", *International Journal of Game Theory* 14(1):1–29, 1985, [doi:10.1007/bf01770224](https://doi.org/10.1007/bf01770224), Section 2 (beliefs spaces and their morphisms).
