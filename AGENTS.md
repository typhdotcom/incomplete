## Documentation

In the development shell, edit marked findings in `docs/Blueprint.lean`
and run `math-blueprint --update`. Run `math-docs update` to refresh
the README reading list and Lean links. After building the library,
`math-docs check --built` checks links against Lean and `math-verify`
checks the headline proofs.
