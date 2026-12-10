# Coefficient block of the inverse joint Fisher information

For a shape $\theta$, design $X$,
offset $o$ and coefficients $\beta$, if $A = X^\top\operatorname{diag}(F_i)X$, with Fisher weights
$F_i = \theta\mu_i/(\theta + \mu_i)$ and $\mu_i = e^{(X\beta)_i + o_i}$ (see `nbFisherWeight`), is
invertible and the total shape information $D = \sum_i d_i$ is nonzero, $d_i$ being the Fisher shape
information of a count with shape $\theta$ and linear predictor $(X\beta)_i + o_i$ (see
`nbShapeFisherInfo`), the coefficient block of the inverse joint Fisher information is $A^{-1}$, the
inverse fixed-shape information.
