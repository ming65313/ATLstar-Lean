# A finite fixed-template axiomatization of ATL* with past

This standalone Lean project formalizes a Hilbert-style axiomatic system
for ATL* extended with the path operators previous \(Y\) and since \(S\).

## Main results

For each fixed positive finite number of agents, the system is sound under
history-preserving concurrent game semantics. It is weakly complete for
original ATL* under perfect-information, perfect-recall, pure-strategy
semantics, and for the extended language under history-preserving
semantics at all path positions. Proofs of original-language formulas may
use \(Y,S\) on intermediate lines.

| Result | Lean declaration |
| --- | --- |
| Soundness and both completeness statements | [`ATLstarPast.PastCompleteness.main_theorem`](lean/ATLstarPast/PastCompleteness.lean) |
| Original-language weak completeness | [`ATLstarPast.AperiodicAutomata.original_weak_completeness_standard`](lean/ATLstarPast/AperiodicAutomata.lean) |
| Weak completeness with past | [`ATLstarPast.PastCompleteness.weak_completeness`](lean/ATLstarPast/PastCompleteness.lean) |

The [fixed template list](lean/ATLstarPast/Calculus.lean) includes all
coalition instances and the four progress templates. The [history tree
construction](lean/ATLstarPast/HistoryTree.lean) proves that one successor
per joint action can satisfy the continuing requests together.

## Build and audit

The project pins Lean 4.36.0 and uses its standard library. It can be built
separately from the other projects in this repository.

```sh
cd lean
lake build
lake env lean ATLstarPastAudit.lean
```

From the project root in PowerShell, run `.\scripts\check.ps1` for the
same checks with logs. Use `-Clean` for a clean rebuild. In VS Code,
open `lean/` or `ATLstarPast.code-workspace`.

