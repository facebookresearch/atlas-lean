# Reduced form and covariance of a linear structural equation model

Let $y = By + \Gamma x + \zeta$ with real matrices of matching sizes, $I - B$ invertible, $x$ and $\zeta$ square-integrable with $\operatorname{Cov}(x, \zeta) = 0$, $\Phi = \operatorname{Cov}(x)$ and $\Psi = \operatorname{Cov}(\zeta)$. Then $y = (I - B)^{-1}(\Gamma x + \zeta)$ and $\operatorname{Cov}(y) = (I - B)^{-1}(\Gamma\Phi\Gamma^{\mathsf T} + \Psi)(I - B)^{-\mathsf T}$, because $\operatorname{Cov}(\Gamma x + \zeta) = \Gamma\Phi\Gamma^{\mathsf T} + \Psi$ and $\operatorname{Cov}(My) = M\operatorname{Cov}(y)M^{\mathsf T}$. The identity is algebraic and carries no causal interpretation by itself.

## Remarks

In Vehkalahti's notation the structural model is equation (1), $\eta = B\eta + \Gamma\xi + \zeta$, with $\eta$ the latent dependent variables, $\xi$ the latent independent variables, $\Phi$ the covariance matrix of $\xi$ and $\Psi$ that of $\zeta$; the $y$ above is this latent $\eta$, not the observed $y$ of the measurement model (2), $y = \Lambda_y \eta + \varepsilon$. The reduced form solves (1), and equation (5) gives the covariance matrix of the observed $y$,

$$\Sigma_{yy} = \Lambda_y (I - B)^{-1} (\Gamma \Phi \Gamma' + \Psi) (I - B')^{-1} \Lambda_y' + \Theta_\varepsilon,$$

which sandwiches the structural covariance above between the loadings $\Lambda_y$ and adds the covariance $\Theta_\varepsilon$ of the measurement errors $\varepsilon$. With $\Lambda_y = I$ and $\Theta_\varepsilon = 0$ it is the covariance displayed above. The notes work with covariance structures, so no means appear in their equations.

## Sources

- K. Vehkalahti, *The matrices of SEM: a few words (and formulas)* (course notes, Structural equation models), University of Helsinki, 2013, Section 'The covariance matrix Σ', equation (5), <https://wiki.helsinki.fi/xwiki/bin/download/SocStats/Structural%20equation%20models%2C%20fall%202014/WebHome/Matrices-of-SEM.pdf?rev=1.2>
