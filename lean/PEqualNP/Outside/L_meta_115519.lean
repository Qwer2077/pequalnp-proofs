import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115519

def circ115519 : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates :=
      [ ⟨.or, [1, 2]⟩
      , ⟨.and, [3, 0]⟩
      , ⟨.or, [7, 8]⟩
      , ⟨.and, [4, 5]⟩
      , ⟨.and, [10, 9]⟩
      , ⟨.or, [4, 5]⟩
      , ⟨.or, [12, 3]⟩
      , ⟨.and, [6, 13]⟩
      , ⟨.or, [11, 14]⟩
      ]
    output := 15 }

lemma eval_circ115519 (b0 b1 b2 b3 b4 b5 b6 : Bool) :
    circ115519.eval [b0, b1, b2, b3, b4, b5, b6] =
      (340282366920938458759381685141887778816 : ℕ).testBit
        ((if b0 = true then 1 else 0) +
         ((if b1 = true then 2 else 0) +
          ((if b2 = true then 4 else 0) +
           ((if b3 = true then 8 else 0) +
            ((if b4 = true then 16 else 0) +
             ((if b5 = true then 32 else 0) +
              (if b6 = true then 64 else 0))))))) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> rfl

end PEqualNP.Outside.L_meta_115519

theorem PEqualNP.Outside.L_meta_115519 :
    PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938458759381685141887778816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 := by
  refine ⟨PEqualNP.Outside.L_meta_115519.circ115519, ?_, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_115519.circ115519, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · intro x
    dsimp only
    have hlist : List.ofFn x = [x 0, x 1, x 2, x 3, x 4, x 5, x 6] := by
      simp [List.ofFn_succ]
    have hidx : PEqualNP.MetaComplexity.tableIndex x =
        (if x 0 = true then 1 else 0) +
        ((if x 1 = true then 2 else 0) +
         ((if x 2 = true then 4 else 0) +
          ((if x 3 = true then 8 else 0) +
           ((if x 4 = true then 16 else 0) +
            ((if x 5 = true then 32 else 0) +
             (if x 6 = true then 64 else 0)))))) := by
      simp [PEqualNP.MetaComplexity.tableIndex, Fin.sum_univ_succ, add_assoc]
    rw [hlist, hidx]
    exact PEqualNP.Outside.L_meta_115519.eval_circ115519 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)
