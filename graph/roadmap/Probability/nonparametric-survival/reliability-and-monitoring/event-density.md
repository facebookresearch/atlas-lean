# Event Density

`eventDensity h τ t = h t * exp (-∫ s in τ..t, h s)`. This raw expression is
defined on all real ages. For a nonnegative locally integrable hazard starting at `τ`, only
`t ≥ τ` is the support region for the finite-event density; the formula does not truncate values
below `τ`. Finite events need not carry total mass one.
