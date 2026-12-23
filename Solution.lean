module

public import Nematic.Claims
public import Nematic.Perron
public import Nematic.Bragg
public import Nematic.Density
public import Nematic.Exhaust
public import Nematic.Order

/-!
# Proofs of the public propositions
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


theorem model_faithfulness : ModelFaithfulness := by
  refine ⟨spin_hermitian,spin_casimir,fun a b => ⟨spin_product a b,quad_formula a b⟩,
    fun L => ⟨simple_torus L,edge_count L,square_card L,torus_degree L⟩,?_⟩
  intro X _ E he J K
  exact ⟨hamiltonian_hermitian J K he,fun ψ => by
    rw [score_eq J K he _ (rep_pure ψ),moment_pure]⟩

theorem nonvacuity : Nonvacuity := fun J K =>
  ⟨fun _ _ => exists_ground J K,fun _ _ => exists_limit J K,exists_bulk J K,exists_minimizer J K⟩

theorem periodic : Periodic := fun _ _ hk ha hb _ =>
  bulk_minimizes (interior_of_ratio hk ha hb)

theorem bragg_intensity : BraggIntensity := fun _ h =>
  ⟨bragg_nonneg h.1,fun _ hf => bragg_le h.1 hf,bragg_limit h⟩

theorem graph_selection : GraphSelection := by
  intro V _ G B J K ω hg ha hk hl hu hw
  obtain ⟨h,h1,h2,h3⟩ := selection (interior_of_ratio hk hl hu) hg ha hw
  have hs := low_signed (interior_of_ratio hk hl hu) hg (hw.low ha)
  exact ⟨h,weak_axes hs h3,h1,h2,fun U hU => ⟨h3 U hU,(h3 U hU).spectrum h hU,h.remote_central hU⟩⟩

theorem density_selection : DensitySelection := by
  intro J K ω hk hl hu hw
  have h := interior_of_ratio hk hl hu
  have hm := hw.elim (bulk_minimizes h) id
  exact ⟨hm.dipole h,hm.pair_zero h,
    weak_axes (hm.signed h (selected_self hm.1.1)) (fun _ => hm.axis h),
    fun _ hU => ⟨hm.axis h hU,(hm.axis h hU).spectrum hm.1.1 hU⟩⟩

theorem graph_nonvacuity : GraphNonvacuity := by
  rintro V _ G hg ⟨d,hd⟩
  exact Exhaust.exists_boxes hg hd

theorem quantum_nematic : QuantumNematic := by
  intro J K hk ha hb
  have hl : -1 < J/K := by linarith
  have hu : J/K < 0 := by linarith
  refine ⟨exists_bulk J K,exists_minimizer J K,?_⟩
  intro ω hw
  have hm := hw.elim (periodic J K hk hl hu ω) id
  have ht := Tile.Patches.tensor_minimum hm hk ha hb
  obtain ⟨hd,hp,_⟩ := density_selection J K ω hk hl hu hw
  exact ⟨hm,ht,lt_of_lt_of_le (by norm_num) ht,bragg_limit hm.1,hd,hp 0⟩

end Nematic
