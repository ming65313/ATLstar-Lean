import ATLstarOpt
namespace ATLstar.Opt
open Formula
abbrev TestF := Formula 2
def p4 : Instruction 2 := .base .p4 bot bot bot
def emptyR : Family 2 0 := fun i => Fin.elim0 i
def badR : Family 2 1 := fun _ => ⟨1,true,atom 0,nextTime (atom 0),bot⟩
def sample : Family 2 3
  | 0 => ⟨1,true,atom 0,atom 1,atom 2⟩
  | 1 => ⟨2,true,atom 0,atom 3,atom 4⟩
  | _ => ⟨1,false,atom 0,atom 5,atom 6⟩
#guard !forbidden sample 0 1
#guard !forbidden sample 0 2
#guard forbidden sample 1 2
#guard (expand (.witness 1 badR)).isNone
#guard (expand (.base .c1 bot bot (bot : TestF))).isNone
#guard (expand (.base .lc bot bot (bot : TestF))).isNone
#guard (expand (.memory [(0,bot)] (atom 0 : TestF))).isNone
#guard (expand (.memory [(1,atom 0),(1,bot)] (atom 0 : TestF))).isNone
#guard (expand (.us [(0,nextTime bot)] (atom 0 : TestF))).isNone
#guard check [.grand (atom 0)] (iffF (can 3 (atom 0)) (somePath (atom 0)) : TestF)
#guard !check [.witness 0 emptyR] (somePath (always top))
#guard check [p4,.witness 0 emptyR] (somePath (always top))
#guard checkLines [⟨p4,[],top⟩,⟨.necG top,[0],always top⟩] (always top)
#guard !checkLines [⟨p4,[],top⟩,⟨.necG top,[1],always top⟩] (always top)
#guard !checkLines [⟨p4,[],bot⟩] bot
#guard (ProofEnumeration.decode (α:=List (Instruction 2))
  (ProofEnumeration.encode [p4,.witness 3 sample])).isSome
-- The Boolean table uses sets of distinct temporal subterms.
#guard Types.valid (imp (always (atom 0)) (nextTime (atom 0)) : TestF)
#guard !Types.valid (imp (nextTime (atom 0)) (atom 0) : TestF)
#guard Types.valid (neg (eventually bot) : TestF)
#guard Types.valid (imp (untilF (atom 0) (atom 1)) (eventually (atom 1)) : TestF)
#guard !Types.valid (imp (eventually (atom 0)) (always (atom 0)) : TestF)
#guard rank (conj (nextTime (atom 0)) (nextTime (atom 0)) : TestF) == 2
def unitArena (a : TestF) : ArenaFor a := ⟨1,0,fun _ _ _ => 0⟩
#guard Types.valid (comp ((task (top : TestF)).requests (unitArena top) (fun _ _ => default)))
#guard ((task (bot : TestF)).names (unitArena bot)).length == 1
#check controller_iff
#check test_bounds
#print axioms Types.valid_iff
#print axioms Types.accepts
#print axioms controller_iff
#print axioms test_bounds
#print mainTheorem
#check double_bound
#print axioms mainTheorem
#print axioms mainClaim
#print axioms sound
#print axioms complete
#print axioms Problem.counter
#print axioms Problem.xi
#print axioms search_correct
#print axioms checker_polynomial
#print axioms double_bound
end ATLstar.Opt
