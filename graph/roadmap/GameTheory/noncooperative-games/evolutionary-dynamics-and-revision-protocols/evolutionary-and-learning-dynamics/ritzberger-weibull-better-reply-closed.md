# Ritzberger-Weibull evolutionary selection of better-reply closed sets

Ritzberger and Weibull characterized the faces of the mixed-strategy space that are asymptotically stable under all sign-preserving selection dynamics as the faces closed under weakly better replies, and showed each contains an essential component of Nash equilibria.

**Setting.** Take a finite normal-form game with players $i\in I$, pure strategy sets $S_i$, state space $\Theta=\prod_i\Delta_i$ and multilinear payoffs $u_i$. For nonempty $H_i\subseteq S_i$ and $H=\prod_i H_i$, the face spanned by $H$ is $\Theta(H)=\{x\in\Theta:\mathrm{supp}\,x_i\subseteq H_i\ \text{for all }i\}$. The weakly better replies to $x$ are $\alpha_i(x)=\{h\in S_i:u_i(e_h,x_{-i})\ge u_i(x)\}$, and $H$ is closed under weakly better replies if $\alpha_i(x)\subseteq H_i$ for all $i$ and all $x\in\Theta(H)$. A regular selection dynamic $\dot x_{ih}=g_{ih}(x)x_{ih}$ (locally Lipschitz $g$ with $\sum_h g_{ih}(x)x_{ih}=0$) is sign-preserving if, whenever $x_{ih}>0$, the sign of $g_{ih}(x)$ equals the sign of $u_i(e_h,x_{-i})-u_i(x)$.

**Theorem (Ritzberger and Weibull 1995).** A face $\Theta(H)$ is asymptotically stable under every regular sign-preserving selection dynamic if and only if $H$ is closed under weakly better replies. Every such face contains an essential component of the set of Nash equilibria, and hence a strategically stable set in the sense of Kohlberg and Mertens.

**Conventions.** Asymptotic stability of the closed set $\Theta(H)$ means Lyapunov stability together with attraction of all states in some neighborhood. An essential component is a connected component of the Nash equilibrium set such that every game with nearby payoffs has an equilibrium near it.

## Depends on

- [Strategically stable set](../../../aggregative-games/strategic-and-large-game-theorems/refinements-and-rationalizability/strategically-stable-set.md)

## Proof depends on

- [Kohlberg-Mertens stable set existence](../../../aggregative-games/strategic-and-large-game-theorems/refinements-and-rationalizability/kohlberg-mertens-stable-set-existence.md)

## Expansion

- If $H$ is closed under weakly better replies, every strategy outside $H$ earns strictly less than average on $\Theta(H)$, hence on a neighborhood; sign preservation makes the total share outside $H$ strictly decrease there, giving asymptotic stability.
- If some $x\in\Theta(H)$ has a weakly better reply outside $H$, construct a sign-preserving dynamic along which states near $x$ drift away from the face.
- A fixed-point argument for perturbed games locates an essential equilibrium component inside a better-reply closed face, and the Kohlberg-Mertens results give a stable set inside it.

## Sources

- Ritzberger, K., and Weibull, J. W. (1995). Evolutionary selection in normal-form games. Econometrica 63, 1371-1399. [doi:10.2307/2171774](https://doi.org/10.2307/2171774)
