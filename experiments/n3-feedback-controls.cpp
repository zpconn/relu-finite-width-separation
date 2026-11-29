// Project initial fixed-feature and hidden-gradient Grams onto the N=3 even modes.
#include <algorithm>
#include <cmath>

extern "C" void gram_sums(const double *parameters, int count, double *out) {
    constexpr double root2 = 1.4142135623730950488;
    constexpr double inv_pi = 0.31830988618379067154;
    constexpr double sin120 = 0.86602540378443864676;
    double sums[10]{};
    for (int k = 0; k < count; ++k) {
        const double a = parameters[3*k];
        const double x = parameters[3*k+1], y = parameters[3*k+2];
        const double z1 = -0.5*x+sin120*y, z2 = -0.5*x-sin120*y;
        const double f0 = std::max(0., x), f12 = std::max(0., z1)+std::max(0., z2);
        const double mean = (f0+f12)/3., cosine = root2*(f0-0.5*f12)/3.;

        const double g0 = double(x>0.), g1 = double(z1>0.), g2 = double(z2>0.);
        const double mean_x = a*(g0-0.5*(g1+g2))/3., mean_y = a*sin120*(g1-g2)/3.;
        const double cos_x = a*root2*(g0+0.25*(g1+g2))/3., cos_y = -0.5*root2*mean_y;
        const double radius = std::sqrt(x*x+y*y);
        const double q_readout = inv_pi*radius, q_hidden = radius>0. ? inv_pi*a*a/radius : 0.;

        sums[0] += mean*mean;
        sums[1] += mean*cosine;
        sums[2] += cosine*cosine;
        sums[3] += mean_x*mean_x+mean_y*mean_y;
        sums[4] += mean_x*cos_x+mean_y*cos_y;
        sums[5] += cos_x*cos_x+cos_y*cos_y;
        sums[6] += q_readout*mean;
        sums[7] += q_readout*cosine;
        sums[8] += q_hidden*mean;
        sums[9] += q_hidden*cosine;
    }
    for (int i = 0; i < 10; ++i) out[i] += sums[i];
}
