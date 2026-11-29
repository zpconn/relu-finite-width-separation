// Share the reviewed projected endpoint solver and exponential root isolator.
#include "gaussian_kink.cpp"

// Before the first contact, a particle follows a single, unrestricted velocity.
// Summing the incoming slab widths over both readout signs gives the range of
// its time primitive. Its extrema occur at the endpoints or a velocity zero.
static double primitive_range(const double* lambda, const double* coeff,
                              int modes, double horizon) {
    const Forcing side{modes, lambda, coeff};
    const double endpoint = side.integral(0., horizon);
    double low = std::min(0., endpoint);
    double high = std::max(0., endpoint);
    for (double t : roots(lambda, coeff, modes, horizon)) {
        const double displacement = side.integral(0., t);
        low = std::min(low, displacement);
        high = std::max(high, displacement);
    }
    return high - low;
}

extern "C" void first_contacts(int count, int modes, double horizon,
                               const double* lambda, const double* left,
                               const double* right, double* widths) {
    for (int i = 0; i < count; ++i) {
        widths[i] = primitive_range(lambda, left+i*modes, modes, horizon)
                  + primitive_range(lambda, right+i*modes, modes, horizon);
    }
}
