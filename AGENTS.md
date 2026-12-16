## Documentation

In the development shell, edit marked findings in `docs/Blueprint.lean`
and run `math-blueprint --update`. Run `math-docs update` to refresh
Lean links, comparator configuration, and finding locations. After
building the library, `math-docs check --built` checks links against Lean
and `math-verify` checks the headline proofs.
