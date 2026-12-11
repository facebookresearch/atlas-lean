# Assign

Read the bits from the all-free increasing-index sweep. Each step chooses the Boolean
with greater formula potential, breaking ties toward true. The fallback false for unset bits
is never used because the sweep visits every index.
